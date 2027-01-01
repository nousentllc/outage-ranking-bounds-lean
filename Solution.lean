module
public import Std
@[expose] public section
namespace Support22
variable {A R : Type}

def dot (xs : List A) (f q : A → Int) : Int :=
  (xs.map fun i => f i * q i).sum

theorem affine (xs : List A) (f p d : A → Int) (k : Int) :
    dot xs f (fun i => k*p i+d i) = k*dot xs f p+dot xs f d := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

theorem cover (xs : List A) (p d : A → Int) (hp : ∀ i ∈ xs, 0 < p i) :
    ∃ k : Int, 0 < k ∧ ∀ i ∈ xs, 0 ≤ k*p i+d i := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨k,hk,hd⟩ := ih (fun i h => hp i (by simp [h]))
    let m := max k (-d a)
    have hm : k ≤ m := by unfold m; omega
    have hn : -d a ≤ m := by unfold m; omega
    refine ⟨m, by omega, ?_⟩
    intro i hi
    have h := hp i hi
    rcases List.mem_cons.mp hi with hia|his
    · subst i
      have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p a by omega) (show 0 ≤ m by omega)
      omega
    · have t := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ p i by omega)
      have v := hd i his
      omega

def fixed (xs : List A) (M : R → A → Int) (p f : A → Int) :=
  ∀ (k : Int), 0 < k → ∀ q : A → Int, (∀ i ∈ xs, 0 ≤ q i) →
    (∀ r, dot xs (M r) q = k*dot xs (M r) p) → dot xs f q = k*dot xs f p

theorem kernelCriterion (xs : List A) (M : R → A → Int) (p f : A → Int)
    (hp : ∀ i ∈ xs, 0 < p i) :
    fixed xs M p f ↔ ∀ d : A → Int, (∀ r, dot xs (M r) d = 0) → dot xs f d = 0 := by
  constructor
  · intro inv d hd
    obtain ⟨k,hk,hq⟩ := cover xs p d hp
    have e := inv k hk (fun i => k*p i+d i) hq (by
      intro r
      rw [affine, hd, Int.add_zero])
    rw [affine] at e
    omega
  · intro annih k _ q _ hq
    have e := annih (fun i => (-k)*p i+q i) (by
      intro r
      rw [affine, hq, Int.neg_mul]
      omega)
    rw [affine, Int.neg_mul] at e
    omega

theorem nested {Q : Type} (coarse fine : Q → Prop) (score : Q → Int) (u : Int)
    (sub : ∀ q, fine q → coarse q) (bound : ∀ q, coarse q → score q ≤ u) :
    ∀ q, fine q → score q ≤ u := fun q h => bound q (sub q h)

theorem dominate (xs : List A) (q f g : A → Int) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hg : ∀ i ∈ xs, f i ≤ g i) : dot xs f q ≤ dot xs g q := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    have t := Int.mul_le_mul_of_nonneg_right (hg i (by simp)) (hq i (by simp))
    have b := ih (fun a h => hq a (by simp [h])) (fun a h => hg a (by simp [h]))
    simp only [dot,List.map_cons,List.sum_cons] at *
    omega

theorem negative (xs : List A) (p q f price : A → Int)
    (hq : ∀ i ∈ xs, 0 ≤ q i) (bound : ∀ i ∈ xs, f i ≤ price i)
    (same : dot xs price q = dot xs price p) (strict : dot xs price p < 0) :
    dot xs f q < 0 := by
  have h := dominate xs q f price hq bound
  omega

theorem leftAffine (xs : List A) (f g q : A → Int) (k : Int) :
    dot xs (fun i => k*f i+g i) q = k*dot xs f q+dot xs g q := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    simp only [dot, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

def price (M : R → A → Int) (w : R → Int) : List R → A → Int
  | [], _ => 0
  | r::rs, i => w r * M r i + price M w rs i

theorem matchedPrice (xs : List A) (p q : A → Int) (M : R → A → Int)
    (w : R → Int) (rows : List R)
    (same : ∀ r ∈ rows, dot xs (M r) q = dot xs (M r) p) :
    dot xs (price M w rows) q = dot xs (price M w rows) p := by
  induction rows with
  | nil =>
    induction xs with
    | nil => simp [dot]
    | cons i xs ih =>
      simp [dot,price] at *
  | cons r rs ih =>
    change dot xs (fun i => w r*M r i+price M w rs i) q =
      dot xs (fun i => w r*M r i+price M w rs i) p
    rw [leftAffine, leftAffine, same r (by simp), ih (fun j h => same j (by simp [h]))]

theorem dualSign (xs : List A) (p q f : A → Int) (M : R → A → Int)
    (w : R → Int) (rows : List R) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (same : ∀ r ∈ rows, dot xs (M r) q = dot xs (M r) p)
    (upper : ∀ i ∈ xs, f i ≤ price M w rows i)
    (strict : dot xs (price M w rows) p < 0) : dot xs f q < 0 :=
  negative xs p q f _ hq upper (matchedPrice xs p q M w rows same) strict
end Support22

open Support22
namespace Extension23
variable {A R : Type}

theorem zeroExtension (old fresh : List A) (p f : A → Int)
    (hz : ∀ i ∈ fresh, p i = 0) :
    dot (old ++ fresh) f p = dot old f p := by
  have h : dot fresh f p = 0 := by
    induction fresh with
    | nil => simp [dot]
    | cons i tail ih =>
      have t := ih (fun a ha => hz a (by simp [ha]))
      simp [dot] at t ⊢
      simp [hz i (by simp), t]
  simp [dot] at h ⊢
  rw [h, Int.add_zero]

theorem extendWithSlack (old fresh : List A) (p q f : A → Int)
    (M : R → A → Int) (w : R → Int) (rows : List R) (e : Int)
    (hz : ∀ i ∈ fresh, p i = 0)
    (hq : ∀ i ∈ old ++ fresh, 0 ≤ q i)
    (same : ∀ r ∈ rows, dot (old ++ fresh) (M r) q = dot old (M r) p)
    (mass : dot (old ++ fresh) (fun _ => 1) q = dot old (fun _ => 1) p)
    (base : ∀ i ∈ old, f i ≤ price M w rows i)
    (add : ∀ i ∈ fresh, f i ≤ e + price M w rows i)
    (he : 0 ≤ e)
    (strict : e * dot old (fun _ => 1) p + dot old (price M w rows) p < 0) :
    dot (old ++ fresh) f q < 0 := by
  have eq := matchedPrice (old ++ fresh) p q M w rows (by
    intro r hr
    rw [same r hr, zeroExtension old fresh p _ hz])
  rw [zeroExtension old fresh p _ hz] at eq
  have h := dominate (old ++ fresh) q f (fun i => e * 1 + price M w rows i) hq (by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · have := base i h
      omega
    · simpa using add i h)
  rw [leftAffine (old ++ fresh) (fun _ => 1) (price M w rows) q e, mass, eq] at h
  omega

theorem exchange {K : Type} (u : A → Int) (v : K → Int)
    (a b : A) (i j k l : K) (hi : k = i) (hj : l = j) :
    (u b + v k) + (u a + v l) = (u a + v i) + (u b + v j) := by
  subst k
  subst l
  omega

theorem leastSlack (xs : List A) (f g : A → Int) (e : Int)
    (upper : ∀ i ∈ xs, f i ≤ e + g i)
    (tight : e = 0 ∨ ∃ i ∈ xs, f i = e + g i) :
    ∀ t : Int, 0 ≤ t → ((∀ i ∈ xs, f i ≤ t + g i) ↔ e ≤ t) := by
  intro t ht
  constructor
  · intro h
    rcases tight with h0|⟨i,hi,eq⟩
    · omega
    · have := h i hi
      omega
  · intro h i hi
    have := upper i hi
    omega
/-- The error need only be paid on the mass assigned to new columns. -/
theorem massPenalty (old fresh : List A) (q f g : A → Int) (e cap : Int)
    (hq : ∀ i ∈ old ++ fresh, 0 ≤ q i)
    (base : ∀ i ∈ old, f i ≤ g i)
    (add : ∀ i ∈ fresh, f i ≤ e + g i)
    (he : 0 ≤ e)
    (limit : dot fresh (fun _ => 1) q ≤ cap) :
    dot (old ++ fresh) f q ≤ dot (old ++ fresh) g q + e * cap := by
  have b := dominate old q f g (fun i hi => hq i (List.mem_append.mpr (.inl hi))) base
  have a := dominate fresh q f (fun i => e*1 + g i)
    (fun i hi => hq i (List.mem_append.mpr (.inr hi))) (by intro i hi; simpa using add i hi)
  rw [leftAffine fresh (fun _ => 1) g q e] at a
  have h := Int.mul_le_mul_of_nonneg_left limit he
  have split (u : A → Int) : dot (old ++ fresh) u q = dot old u q + dot fresh u q := by
    simp [dot]
  rw [split f, split g]
  omega

theorem necessaryMass (old fresh : List A) (q f g : A → Int) (e cost : Int)
    (hq : ∀ i ∈ old ++ fresh, 0 ≤ q i)
    (base : ∀ i ∈ old, f i ≤ g i)
    (add : ∀ i ∈ fresh, f i ≤ e + g i)
    (he : 0 ≤ e)
    (priceBound : dot (old ++ fresh) g q ≤ -cost)
    (contact : 0 ≤ dot (old ++ fresh) f q) :
    cost ≤ e * dot fresh (fun _ => 1) q := by
  have := massPenalty old fresh q f g e _ hq base add he (Int.le_refl _)
  omega
end Extension23

open Support22
namespace Radius24
variable {A : Type}

def moved (xs : List A) (p q : A → Int) :=
  (xs.map fun i => max (q i - p i) 0).sum

theorem balance (xs : List A) (p q : A → Int) :
    moved xs p q - moved xs q p =
    dot xs (fun _ => 1) q - dot xs (fun _ => 1) p := by
  induction xs with
  | nil => simp [moved,dot]
  | cons i xs ih =>
    simp only [moved,dot,List.map_cons,List.sum_cons,Int.one_mul] at *
    omega

theorem halfL1 (xs : List A) (p q : A → Int)
    (mass : dot xs (fun _ => 1) q = dot xs (fun _ => 1) p) :
    2 * moved xs p q = (xs.map fun i => (q i - p i).natAbs.cast : List Int).sum := by
  have h := balance xs p q
  suffices moved xs p q + moved xs q p =
      (xs.map fun i => (q i - p i).natAbs.cast : List Int).sum by omega
  clear h mass
  induction xs with
  | nil => simp [moved]
  | cons i xs ih =>
    simp only [moved,List.map_cons,List.sum_cons] at *
    omega

theorem hinge (u v w k : Int) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (hw : -k ≤ w) :
    -(k * max (v-u) 0) ≤ w*v + max (-w) 0*u := by
  by_cases h : 0 ≤ w
  · have a := Int.mul_nonneg h hv
    have b := Int.mul_nonneg hk (show 0 ≤ max (v-u) 0 by omega)
    rw [Int.max_eq_right (show -w ≤ 0 by omega), Int.zero_mul]
    omega
  rw [Int.max_eq_left (show 0 ≤ -w by omega), Int.neg_mul]
  by_cases t : v ≤ u
  · have a := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ -w by omega)
    rw [Int.neg_mul, Int.neg_mul] at a
    rw [Int.max_eq_right (show v-u ≤ 0 by omega), Int.mul_zero]
    omega
  have b := Int.mul_le_mul_of_nonneg_right hw (show 0 ≤ v-u by omega)
  rw [Int.neg_mul,Int.mul_sub w] at b
  rw [Int.max_eq_left (show 0 ≤ v-u by omega)]
  omega

theorem priceBound (xs : List A) (p q w : A → Int) (k : Int)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hk : 0 ≤ k) (hw : ∀ i ∈ xs, -k ≤ w i) :
    -(k * moved xs p q) ≤ dot xs w q + dot xs (fun i => max (-w i) 0) p := by
  induction xs with
  | nil => simp [moved,dot]
  | cons i xs ih =>
    have a := hinge (p i) (q i) (w i) k (hp i (by simp)) (hq i (by simp)) hk (hw i (by simp))
    have b := ih (fun t h => hp t (by simp [h])) (fun t h => hq t (by simp [h]))
      (fun t h => hw t (by simp [h]))
    simp only [moved,dot,List.map_cons,List.sum_cons,Int.mul_add] at b ⊢
    omega

theorem strictMix (x y target k : Int) (hx : target ≤ x) (hy : target < y)
    (hk : 0 ≤ k) : (k+1)*target < k*x+y := by
  have := Int.mul_le_mul_of_nonneg_left hx hk
  rw [Int.add_mul,Int.one_mul]
  omega
theorem radius (xs : List A) (p q w : A → Int) (k bound : Int)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hk : 0 ≤ k) (hw : ∀ i ∈ xs, -k ≤ w i)
    (report : dot xs w q ≤ bound) :
    -bound - dot xs (fun i => max (-w i) 0) p ≤ k * moved xs p q := by
  have := priceBound xs p q w k hp hq hk hw
  omega

theorem mixCost (xs : List A) (p q r : A → Int) (k : Int) (hk : 0 ≤ k) :
    moved xs (fun i => (k+1)*p i) (fun i => k*q i+r i) ≤
      k*moved xs p q + moved xs p r := by
  induction xs with
  | nil => simp [moved]
  | cons i xs ih =>
    have a := Int.mul_le_mul_of_nonneg_left
      (show q i - p i ≤ max (q i - p i) 0 by omega) hk
    have b := Int.mul_nonneg hk (show 0 ≤ max (q i - p i) 0 by omega)
    rw [Int.mul_sub] at a
    simp only [moved,List.map_cons,List.sum_cons] at ih ⊢
    rw [Int.add_mul,Int.one_mul,Int.mul_add k (max _ _)]
    omega
end Radius24
