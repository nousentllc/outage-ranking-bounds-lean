module
public import Std
@[expose] public section
namespace Support22
variable {A R : Type}

def dot (xs : List A) (f q : A → Int) : Int :=
  (xs.map fun i => f i * q i).sum

theorem affine (xs : List A) (f p d : A → Int) (k : Int) :
    dot xs f (fun i => k*p i+d i) = k*dot xs f p+dot xs f d := by sorry

theorem cover (xs : List A) (p d : A → Int) (hp : ∀ i ∈ xs, 0 < p i) :
    ∃ k : Int, 0 < k ∧ ∀ i ∈ xs, 0 ≤ k*p i+d i := by sorry

def fixed (xs : List A) (M : R → A → Int) (p f : A → Int) :=
  ∀ (k : Int), 0 < k → ∀ q : A → Int, (∀ i ∈ xs, 0 ≤ q i) →
    (∀ r, dot xs (M r) q = k*dot xs (M r) p) → dot xs f q = k*dot xs f p

theorem kernelCriterion (xs : List A) (M : R → A → Int) (p f : A → Int)
    (hp : ∀ i ∈ xs, 0 < p i) :
    fixed xs M p f ↔ ∀ d : A → Int, (∀ r, dot xs (M r) d = 0) → dot xs f d = 0 := by sorry

theorem nested {Q : Type} (coarse fine : Q → Prop) (score : Q → Int) (u : Int)
    (sub : ∀ q, fine q → coarse q) (bound : ∀ q, coarse q → score q ≤ u) :
    ∀ q, fine q → score q ≤ u := by sorry

theorem dominate (xs : List A) (q f g : A → Int) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hg : ∀ i ∈ xs, f i ≤ g i) : dot xs f q ≤ dot xs g q := by sorry

theorem negative (xs : List A) (p q f price : A → Int)
    (hq : ∀ i ∈ xs, 0 ≤ q i) (bound : ∀ i ∈ xs, f i ≤ price i)
    (same : dot xs price q = dot xs price p) (strict : dot xs price p < 0) :
    dot xs f q < 0 := by sorry

theorem leftAffine (xs : List A) (f g q : A → Int) (k : Int) :
    dot xs (fun i => k*f i+g i) q = k*dot xs f q+dot xs g q := by sorry

def price (M : R → A → Int) (w : R → Int) : List R → A → Int
  | [], _ => 0
  | r::rs, i => w r * M r i + price M w rs i

theorem matchedPrice (xs : List A) (p q : A → Int) (M : R → A → Int)
    (w : R → Int) (rows : List R)
    (same : ∀ r ∈ rows, dot xs (M r) q = dot xs (M r) p) :
    dot xs (price M w rows) q = dot xs (price M w rows) p := by sorry

theorem dualSign (xs : List A) (p q f : A → Int) (M : R → A → Int)
    (w : R → Int) (rows : List R) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (same : ∀ r ∈ rows, dot xs (M r) q = dot xs (M r) p)
    (upper : ∀ i ∈ xs, f i ≤ price M w rows i)
    (strict : dot xs (price M w rows) p < 0) : dot xs f q < 0 := by sorry
end Support22

open Support22
namespace Extension23
variable {A R : Type}

theorem zeroExtension (old fresh : List A) (p f : A → Int)
    (hz : ∀ i ∈ fresh, p i = 0) :
    dot (old ++ fresh) f p = dot old f p := by sorry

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
    dot (old ++ fresh) f q < 0 := by sorry

theorem exchange {K : Type} (u : A → Int) (v : K → Int)
    (a b : A) (i j k l : K) (hi : k = i) (hj : l = j) :
    (u b + v k) + (u a + v l) = (u a + v i) + (u b + v j) := by sorry

theorem leastSlack (xs : List A) (f g : A → Int) (e : Int)
    (upper : ∀ i ∈ xs, f i ≤ e + g i)
    (tight : e = 0 ∨ ∃ i ∈ xs, f i = e + g i) :
    ∀ t : Int, 0 ≤ t → ((∀ i ∈ xs, f i ≤ t + g i) ↔ e ≤ t) := by sorry

theorem massPenalty (old fresh : List A) (q f g : A → Int) (e cap : Int)
    (hq : ∀ i ∈ old ++ fresh, 0 ≤ q i)
    (base : ∀ i ∈ old, f i ≤ g i)
    (add : ∀ i ∈ fresh, f i ≤ e + g i)
    (he : 0 ≤ e)
    (limit : dot fresh (fun _ => 1) q ≤ cap) :
    dot (old ++ fresh) f q ≤ dot (old ++ fresh) g q + e * cap := by sorry

theorem necessaryMass (old fresh : List A) (q f g : A → Int) (e cost : Int)
    (hq : ∀ i ∈ old ++ fresh, 0 ≤ q i)
    (base : ∀ i ∈ old, f i ≤ g i)
    (add : ∀ i ∈ fresh, f i ≤ e + g i)
    (he : 0 ≤ e)
    (priceBound : dot (old ++ fresh) g q ≤ -cost)
    (contact : 0 ≤ dot (old ++ fresh) f q) :
    cost ≤ e * dot fresh (fun _ => 1) q := by sorry

end Extension23

open Support22
namespace Radius24
variable {A : Type}

def moved (xs : List A) (p q : A → Int) :=
  (xs.map fun i => max (q i - p i) 0).sum

theorem balance (xs : List A) (p q : A → Int) :
    moved xs p q - moved xs q p =
    dot xs (fun _ => 1) q - dot xs (fun _ => 1) p := by sorry

theorem halfL1 (xs : List A) (p q : A → Int)
    (mass : dot xs (fun _ => 1) q = dot xs (fun _ => 1) p) :
    2 * moved xs p q = (xs.map fun i => (q i - p i).natAbs.cast : List Int).sum := by sorry

theorem hinge (u v w k : Int) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (hw : -k ≤ w) :
    -(k * max (v-u) 0) ≤ w*v + max (-w) 0*u := by sorry

theorem priceBound (xs : List A) (p q w : A → Int) (k : Int)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hk : 0 ≤ k) (hw : ∀ i ∈ xs, -k ≤ w i) :
    -(k * moved xs p q) ≤ dot xs w q + dot xs (fun i => max (-w i) 0) p := by sorry

theorem strictMix (x y target k : Int) (hx : target ≤ x) (hy : target < y)
    (hk : 0 ≤ k) : (k+1)*target < k*x+y := by sorry

theorem radius (xs : List A) (p q w : A → Int) (k bound : Int)
    (hp : ∀ i ∈ xs, 0 ≤ p i) (hq : ∀ i ∈ xs, 0 ≤ q i)
    (hk : 0 ≤ k) (hw : ∀ i ∈ xs, -k ≤ w i)
    (report : dot xs w q ≤ bound) :
    -bound - dot xs (fun i => max (-w i) 0) p ≤ k * moved xs p q := by sorry

theorem mixCost (xs : List A) (p q r : A → Int) (k : Int) (hk : 0 ≤ k) :
    moved xs (fun i => (k+1)*p i) (fun i => k*q i+r i) ≤
      k*moved xs p q + moved xs p r := by sorry

end Radius24
