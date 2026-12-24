module

public import CoreLean.RetainedPairSpace
public import CoreLean.ContractedGeometry

@[expose] public section

/-!
# Families of pairs and regular terms (`def:pair-families`, `def:regular-terms`)

BALABAN_CORE.tex (`caba3218c234`, lines 7505–7532).

* `pairCoords`, `PairManifold`: a pair on the bonds of `X` as a point of `(G^c)^𝖻 × (𝔤^c)^𝖻 ⊂ M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`,
  where `𝖻` is the set of positive bonds of `X`.
* `HolomorphicOnPairs f 𝔇`: `f` is holomorphic on the set `𝔇`, the restriction of a holomorphic function on an
  open subset of the manifold of pairs containing `𝔇`. A function on an open subset of a complex submanifold is
  holomorphic iff near every point it is the restriction of a holomorphic function of the ambient coordinates.
  This local form is the one stated.
* **`def:pair-families`**: `PairFamily` (a holomorphic map from an open polydisc of `ℂ^m` into the manifold of
  pairs) and `HolomorphicAlongFamilies`.
* `linearSize S j X`: `d_j(X)`, the linear size `eq:contracted-size` for the grid `π_j`. It is computed by
  `Contracted.Grid.d`, on the same torus, for the grid of side `Ma_j` with `2L^{m_𝕋+k-m_M-j}` cubes per circle.
  For a connected union of cubes this is the infimum of `def:localisation`(iii).
* `fullSeq`: the sequence `Ω₁ = ⋯ = Ω_j = 𝕋`, `Ω_i = ∅` for `i > j`, of (iv). Its layers are empty except
  `Γ_j = T^{(j)}`. `TorusIsometry`: the isometries of the torus mapping `T^{(j)}` onto itself, `x ↦ Px + t` with a
  signed permutation `P` and `t ∈ T^{(j)}` (the isometries of `ℝ⁴` for `|·|_∞` or the Euclidean norm preserving the
  period lattice are the signed permutations). `isometryConfig r U` is `rU`, `(rU)(rb) = U(b)` on oriented bonds.
* `translatePair`, `permutePair`: the transports `r_*q` of (v) and (vi) (`def:grid-maps`(ii), (iii)).
* **`def:regular-terms`** (`RegularTerms`): the properties (i)–(vi), and the sums `regularSumAt`
  (`eq:regular-covariance`) and `regularSum` (`eq:regular-sum`).

The terms are a function `E X q z` for every set `X` of the torus, pair `q` on the bonds of `X`, and point `z`.
The properties are required for `X ∈ 𝐃_j` and `z ∈ T^{(j)} ∩ X`, the manuscript's family. The minimal
configurations of (iv) are those of `MinimalField` with the constant `a^v_0` of `DerivedConstants`, the constant of
`thm:minimiser`. The sums over `X` and `z` are finite sums (`finsum`) over the finitely many domains and points.
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-! ### Holomorphy on sets of pairs -/

noncomputable instance (X : Set Torus) : Fintype (XBonds S X) := Fintype.ofFinite _

/-- The ambient coordinates `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻` of a pair on the bonds of `X`. -/
abbrev PairCoords (X : Set Torus) := (XBonds S X → Mat) × (XBonds S X → Mat)

/-- The coordinates of a pair. -/
def pairCoords {X : Set Torus} (q : PairOn (N := N) S X) : PairCoords (N := N) S X := (fun b => (q.1 b : Mat), q.2)

theorem pairCoords_injective (X : Set Torus) : Function.Injective (pairCoords (N := N) S (X := X)) := by
  intro q q' h
  simp only [pairCoords, Prod.mk.injEq] at h
  refine Prod.ext (funext fun b => Units.ext (congrFun h.1 b)) h.2

/-- The complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs on the bonds of `X`. -/
def PairManifold (G : GaugeGroup N) (X : Set Torus) : Set (PairOn (N := N) S X) :=
  {q | ∀ b, q.1 b ∈ G.complexified ∧ q.2 b ∈ G.lieC}

/-- **A holomorphic function on a set `𝔇` of pairs**: on an open set of the ambient coordinates containing `𝔇`, the
function agrees near every point of the manifold of pairs with a holomorphic function of the coordinates. -/
def HolomorphicOnPairs (G : GaugeGroup N) {X : Set Torus} (f : PairOn (N := N) S X → ℂ) (𝔇 : Set (PairOn (N := N) S X)) : Prop :=
  ∃ O : Set (PairCoords (N := N) S X), IsOpen O ∧ (∀ q ∈ 𝔇, pairCoords S q ∈ O) ∧
    ∀ q ∈ PairManifold S G X, pairCoords S q ∈ O →
      ∃ F : PairCoords (N := N) S X → ℂ, AnalyticAt ℂ F (pairCoords S q) ∧
        ∀ᶠ y in nhds (pairCoords S q), ∀ q' ∈ PairManifold S G X, pairCoords S q' = y → f q' = F y

/-- The open polydisc `{z | |z_i - c_i| < r_i}` of `ℂ^m`. -/
def polydisc {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) : Set (Fin m → ℂ) := {z | ∀ i, ‖z i - c i‖ < r i}

/-- **`def:pair-families`**: a family of pairs on `X`, a holomorphic map from an open polydisc of `ℂ^m` to the
manifold of the pairs on the bonds of `X`. -/
structure PairFamily (G : GaugeGroup N) (X : Set Torus) where
  m : ℕ
  centre : Fin m → ℂ
  radius : Fin m → ℝ
  radius_pos : ∀ i, 0 < radius i
  map : (Fin m → ℂ) → PairOn (N := N) S X
  holo : DifferentiableOn ℂ (fun z => pairCoords S (map z)) (polydisc centre radius)
  mem : ∀ z ∈ polydisc centre radius, map z ∈ PairManifold S G X

/-- **`def:pair-families`**: `f` is holomorphic along the families of `𝔇`: its composition with every family of pairs
whose image lies in `𝔇` is holomorphic. -/
def HolomorphicAlongFamilies (G : GaugeGroup N) {X : Set Torus} (f : PairOn (N := N) S X → ℂ) (𝔇 : Set (PairOn (N := N) S X)) :
    Prop :=
  ∀ φ : PairFamily S G X, (∀ z ∈ polydisc φ.centre φ.radius, φ.map z ∈ 𝔇) →
    DifferentiableOn ℂ (fun z => f (φ.map z)) (polydisc φ.centre φ.radius)

/-! ### The linear size `d_j(X)` -/

/-- The number of cubes of `π_j` per coordinate circle. -/
def scaleCells (j : ℕ) : ℕ := 2 * S.L ^ (S.mT + S.k - (S.mM + j))

/-- The grid `π_j` of side `Ma_j` as a grid of `Contracted`. -/
def scaleGrid (j : ℕ) : Contracted.Grid where
  s := gridSide S (S.L ^ S.mM) j
  N := scaleCells S j
  a := gridSide S (S.L ^ S.mM) j
  n := scaleCells S j
  ha := gridSide_pos S S.mM j
  hP := rfl
  hn := ⟨by unfold scaleCells; have := S.Lpos; positivity⟩

theorem scaleGrid_period {j : ℕ} (hj : j ≤ S.k) :
    (scaleGrid S j).s * (scaleGrid S j).N = ellT S.L S.mT := by
  have h := ellT_eq_gridSide S (m := S.mM) (j := j) (by have := S.mM_le; omega)
  simp only [scaleGrid, scaleCells] at h ⊢
  rw [h]
  ring

/-- The cubes of `π_j` contained in `X`, as indices of `scaleGrid`. -/
def scaleCubesIn {j : ℕ} (hj : j ≤ S.k) (X : Set Torus) : Finset (scaleGrid S j).Idx := by
  classical
  exact Finset.univ.filter fun c => ∀ z ∈ (scaleGrid S j).cube c,
    (cast (congrArg (fun p => Fin 4 → AddCircle p) (scaleGrid_period S hj)) z : Torus) ∈ X

/-- **`d_j(X)`**, the linear size `eq:contracted-size` of `X` for the grid `π_j` (`def:localisation`(iii), (iv)). -/
def linearSize (j : ℕ) (X : Set Torus) : ℝ := by
  classical
  exact if hj : j ≤ S.k then (scaleGrid S j).d (scaleCubesIn S hj X) ∅ else 0

/-! ### The isometries and transports of (iv)–(vi) -/

/-- A signed permutation of the coordinates, `(Px)_{σ(μ)} = ε_μx_μ`; `neg μ` means `ε_μ = -1`. -/
structure SignedPerm where
  σ : Equiv.Perm (Fin 4)
  neg : Fin 4 → Bool

namespace SignedPerm

variable (P : SignedPerm) {n : ℕ}

/-- `ε_μ` in `ZMod n`. -/
def sgn (μ : Fin 4) : ZMod n := if P.neg μ then -1 else 1

/-- `Px` on the sites. -/
def apply (x : Site n) : Site n := fun ν => P.sgn (P.σ.symm ν) * x (P.σ.symm ν)

/-- `P^{-1}y` on the sites. -/
def inv (y : Site n) : Site n := fun μ => P.sgn μ * y (P.σ μ)

/-- `Pz` on the torus. -/
def applyT {p : ℝ} (z : Tor p) : Tor p :=
  fun ν => if P.neg (P.σ.symm ν) then -z (P.σ.symm ν) else z (P.σ.symm ν)

/-- The transport `P_*𝐔` of a configuration, `(P_*𝐔)(Pb) = 𝐔(b)` on the oriented bonds, on the positive bonds:
the image of a positive bond of the direction `μ` has the direction `σ(μ)` and is negative if `ε_μ = -1`. -/
def config (t : Site n) (U : Config N n) : Config N n := fun ν y =>
  if P.neg (P.σ.symm ν) then (U (P.σ.symm ν) (P.inv (y + unit n ν - t)))⁻¹ else U (P.σ.symm ν) (P.inv (y - t))

/-- The transport `P_*A` of a `1`-form (`def:grid-maps`(iii)): `(P_*A)(Pb) = A(b)` if `Pb` is positive, and
`(P_*A)((Pb)^{-1}) = -Ad_{𝐔(b)}^{-1}A(b)` if it is negative. -/
def form (U : Config N n) (A : Form1 N n) : Form1 N n := fun ν y =>
  if P.neg (P.σ.symm ν) then
    -Ad ((U (P.σ.symm ν) (P.inv (y + unit n ν)))⁻¹) (A (P.σ.symm ν) (P.inv (y + unit n ν)))
  else A (P.σ.symm ν) (P.inv y)

end SignedPerm

/-- An isometry `x ↦ Px + t` of the torus mapping `T^{(j)}` onto itself: a signed permutation and a translation
by a point `t` of `T^{(j)}`. -/
structure TorusIsometry (j : ℕ) where
  P : SignedPerm
  t : Fine
  t_mem : S.ef t ∈ S.TL j

/-- `rU`, with `(rU)(rb) = U(b)` for the oriented bonds `b` of `T^{(0)}`. -/
def isometryConfig {j : ℕ} (r : TorusIsometry S j) (U : Cfg) : Cfg := r.P.config r.t U

/-- The sequence `Ω₁ = ⋯ = Ω_j = 𝕋`, `Ω_i = ∅` for `i > j`, with the block size and separation of `S`. -/
def fullSeq (j : ℕ) (hj : j ≤ S.k) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := S.mM
  mM_le := S.mM_le
  R := S.R
  one_le_R := S.one_le_R
  Ω := fun i => if i ≤ j then univ else ∅
  Ω_zero := by simp
  Ω_succ := by
    intro i
    by_cases h : i + 1 ≤ j
    · simp [h, (by omega : i ≤ j)]
    · simp [h]
  Ω_top := by
    intro i hi
    show (if i ≤ j then univ else ∅) = ∅
    exact if_neg (by omega)
  cubes := by
    intro i _ _
    by_cases h : i ≤ j
    · simp only [h, if_true]
      refine ⟨Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k i), subset_rfl, ?_⟩
      refine (eq_univ_of_forall fun z => ?_).symm
      have hs : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i := by
        have := Lattices.sp_pos (k := S.k) S.Lpos i
        have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
        positivity
      obtain ⟨c, hc, hz⟩ := cells_cover hs z
      exact mem_iUnion₂.2 ⟨c, hc, hz⟩
    · simp only [h, if_false]
      exact ⟨∅, empty_subset _, by simp⟩
  sep := by
    intro i _ _ hc hne
    by_cases h : i ≤ j
    · simp [h] at hc
    · have h' : ¬ i + 1 ≤ j := by omega
      exact absurd hne (by
        show ¬ (if i + 1 ≤ j then (univ : Set (Tor (ellT S.L S.mT))) else ∅).Nonempty
        rw [if_neg h']
        exact Set.not_nonempty_empty)

/-- The translation `r_*q` of a pair on `X` by a fine vector `t`: the pair on `rX = X + t` whose value at the image
of a bond is the value at the bond. -/
def translatePair {X : Set Torus} (t : Fine) (q : PairOn (N := N) S X) : PairOn (N := N) S ((fun z => z + S.ef t) '' X) :=
  restrictPair S _ (fun μ y => pairConfig S q μ (y - t)) (fun μ y => formValue S X q.2 μ (y - t))

/-- The transport `P_*q` of a pair on `X` by a signed permutation (`def:grid-maps`(iii)). -/
def permutePair (P : SignedPerm) {X : Set Torus} (q : PairOn (N := N) S X) : PairOn (N := N) S (P.applyT '' X) :=
  restrictPair S _ (P.config 0 (pairConfig S q)) (P.form (pairConfig S q) (formValue S X q.2))

/-- The gauge transform `(𝐔^w, Ad_w𝐉)` of a pair on `X`. -/
def gaugePair {X : Set Torus} (w : Fine → GLN) (q : PairOn (N := N) S X) : PairOn (N := N) S X :=
  restrictPair S X ((pairConfig S q).gauge w) (AdF1 w (formValue S X q.2))

/-- `X` is the image under the covering map of a set lying in a cube of side less than `ℓ_𝕋/2`. -/
def SmallLift (X : Set Torus) : Prop :=
  ∃ (c : Fin 4 → ℝ) (s : ℝ), s < ellT S.L S.mT / 2 ∧
    X ⊆ minimalOrbitCoverProjection S '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s}

/-- The pair `(U|_X, J(U)|_X)` of a configuration of the torus and its current. -/
def currentPair (hG : G.LieInput) (X : Set Torus) (U : Cfg) : PairOn (N := N) S X :=
  restrictPair S X U (current (aC S) hG U)

/-! ### Regular terms -/

variable {S} {hG : G.LieInput}

/-- The terms of a family, one function for each set `X` and point `z`. -/
abbrev TermFamily (S : SeqDom) := ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X → Tor (ellT S.L S.mT) → ℂ

/-- `𝐄(U, z) = Σ_{X ∈ 𝐃_j, X ∋ z} 𝐄(X, (U|_X, J(U)|_X), z)` (`eq:regular-covariance`). -/
def regularSumAt (hG : G.LieInput) (j : ℕ) (E : TermFamily (N := N) S) (U : Cfg) (z : Torus) : ℂ :=
  ∑ᶠ (X : Set Torus) (_ : IsLocDomain S j X ∧ z ∈ X), E X (currentPair S hG X U) z

/-- **`eq:regular-sum`**: `𝐄(Λ, U, z) = Σ_{X ∈ 𝐃_j, z ∈ X ⊂ Λ} 𝐄(X, (U|_X, J(U)|_X), z)`. -/
def regularSum (hG : G.LieInput) (j : ℕ) (E : TermFamily (N := N) S) (Λ : Set Torus) (U : Cfg) (z : Torus) : ℂ :=
  ∑ᶠ (X : Set Torus) (_ : IsLocDomain S j X ∧ z ∈ X ∧ X ⊆ Λ), E X (currentPair S hG X U) z

/-- **`def:regular-terms`**: a family of regular terms at scale `j` with the constants `α₀`, `α₁`, `E₀`, `κ`. -/
structure RegularTerms (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ E₀ κ : ℝ) where
  /-- The terms `𝐄(X, ·, z)`. -/
  E : TermFamily (N := N) S
  /-- (i) Locality and analyticity. -/
  holo : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X,
    HolomorphicOnPairs S G (fun q => E X q z) (pairSpace₂ Q j X α₀ α₁)
  /-- (ii) Gauge invariance. -/
  gauge_inv : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → E X (gaugePair S w q) z = E X q z
  /-- (iii) The bound. -/
  bound : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  /-- (iv) Covariance of the sum. -/
  sum_covariant : ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S j)
    (B : LBond (fullSeq S j hj) → Mat), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U : Cfg, MinimalField (fullSeq S j hj) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
      (∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁) →
      (∀ X, IsLocDomain S j X → currentPair S hG X (isometryConfig S r U) ∈ pairSpace₂ Q j X α₀ α₁) →
      ∑ᶠ (z : Torus) (_ : z ∈ S.TL j), regularSumAt hG j E (isometryConfig S r U) z =
        ∑ᶠ (z : Torus) (_ : z ∈ S.TL j), regularSumAt hG j E U z
  /-- (v) Covariance of the terms under the translations by vectors of `Ma_j ℤ⁴`. -/
  grid_covariant : ∀ t : Fine, Blocks.InLat S.L (S.mM + j) t →
    ∀ X, IsLocDomain S j X → SmallLift S X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
      translatePair S t q ∈ pairSpace₂ Q j _ α₀ α₁ →
      E _ (translatePair S t q) (z + S.ef t) = E X q z
  /-- (vi) Covariance of the terms under the permutations of the coordinates (all signs positive), at the real pairs. -/
  perm_covariant : ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X,
    ∀ q ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      permutePair S P q ∈ pairSpace₂ Q j _ α₀ α₁ →
      E _ (permutePair S P q) (P.applyT z) = E X q z
  /-- (vii) The terms do not depend on the second entry at the bonds of `X` which are not interior (the remark after
  `def:regular-terms`; the clause is missing from the core's definition, see `FINDINGS.md`). -/
  interior_local : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, q.1 = q'.1 →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) → E X q z = E X q' z

end RetainedSmallField
end CoreLean
