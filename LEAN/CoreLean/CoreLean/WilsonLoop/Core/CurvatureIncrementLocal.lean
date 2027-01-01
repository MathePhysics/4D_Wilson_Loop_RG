module

public import CoreLean.CurvatureProduct
public import CoreLean.RetainedPairGeometry
public import CoreLean.RetainedUnitCircCompare
import CoreLean.CubeBall
import CoreLean.DT4c
import CoreLean.LR3
import CoreLean.NearDataPoint
import CoreLean.SA2e
import CoreLean.SS4a
import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator

/-!
# The curvature increment at the plaquettes of a domain

For a configuration `V` and a form `B`, the curvature of the moved configuration `e^{iaB}V`
differs from that of `V` by the linear term `D_V B` and the nonlinear increment
`Θ = F(e^{iaB}V) - F(V) - D_V B` (`curvIncrement`). By Core `eq:curvature-product`,
`Θ_{κλ} = i[B_κ, B_λ] + Θ'_{κλ}` (`commutatorForm`) with a remainder `Θ'` of the order of `a`.
This file gives the local form of that estimate, the forms `(K, 0, -D*_U K)` of a `2`-form on a
domain, and the Hölder number of the commutator form.

## Main definitions

* `curvIncrement`: the increment `Θ = F(e^{iaB}V) - F(V) - D_V B`.
* `commutatorForm`: the `2`-form `i[B_μ, B_ν]`.

## Main statements

* `norm_curvIncrement_sub_commutatorForm_le`: `eq:curvature-product` with the configuration in
  `G^c` and the form in `𝔤^c` on the four bonds of the plaquette only.
* `RetainedSmallField.DivergenceFormsOn.of_form2`: a `2`-form `K` on `X` gives the forms
  `(K, 0, -D*_U K)` of the second entry `0` (`def:local-divergence-form`).
* `RetainedSmallField.sq_mul_norm_curv_le_of_plaqBoundHS`: the curvature at the small plaquettes of
  a set.
* `RetainedSmallField.holderNormOn_le_of_norm_sub_le`: a Hölder number at the scale `j` from the
  transported differences; a quotient over a distance of at least `a₀` loses the factor `a_j/a₀`.
* `RetainedSmallField.sq_mul_holder2On_commutatorForm_le`: `a_j²‖i[B, B]‖^{(j)}_{β,X} ≤ 4ρ²`.

## References

Core `eq:curvature-product`, `def:local-divergence-form`; Supplement `lem:moved-families`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-! ### The commutator form and the curvature increment -/

/-- The commutator form `i[B_μ, B_ν]` of a `1`-form (the quadratic part of Core
`eq:curvature-product`). -/
def commutatorForm (B : Form1 N n) : Form2 N n :=
  fun μ ν x => Complex.I • (B μ x * B ν x - B ν x * B μ x)

theorem commutatorForm_apply (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    commutatorForm B μ ν x = Complex.I • (B μ x * B ν x - B ν x * B μ x) := rfl

theorem commutatorForm_antisymm (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    commutatorForm B ν μ x = -commutatorForm B μ ν x := by
  rw [commutatorForm_apply, commutatorForm_apply, ← smul_neg, neg_sub]

theorem norm_commutatorForm_le (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    ‖commutatorForm B μ ν x‖ ≤ 2 * (‖B μ x‖ * ‖B ν x‖) := by
  rw [commutatorForm_apply, norm_smul, Complex.norm_I, one_mul]
  exact norm_commutator_le _ _

theorem Ad_commutatorForm (g : GLN) (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    Ad g (commutatorForm B μ ν x) =
      Complex.I • (Ad g (B μ x) * Ad g (B ν x) - Ad g (B ν x) * Ad g (B μ x)) := by
  rw [commutatorForm_apply, Ad_smul, Ad_sub, Ad_mul_mul, Ad_mul_mul]

theorem commutatorForm_mem_lieC (hG : G.LieInput) {B : Form1 N n} {μ ν : Fin 4} {x : Site n}
    (hμ : B μ x ∈ G.lieC) (hν : B ν x ∈ G.lieC) : commutatorForm B μ ν x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ (GaugeGroup.commutator_mem_lieC hG hμ hν)

section Increment

variable [NeZero n] (a : ℂ) (hG : G.LieInput)

/-- **The nonlinear curvature increment** `Θ = F(e^{iaB}V) - F(V) - D_V B` (Core
`eq:curvature-product`, Supplement `lem:moved-families`). -/
def curvIncrement (V : Config N n) (B : Form1 N n) : Form2 N n :=
  curv a hG (expMul a B V) - curv a hG V - D1 a V B

omit [NeZero n] in
theorem curvIncrement_apply (V : Config N n) (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    curvIncrement a hG V B μ ν x =
      curv a hG (expMul a B V) μ ν x - curv a hG V μ ν x - D1 a V B μ ν x := rfl

theorem curvIncrement_antisymm (V : Config N n) (B : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    curvIncrement a hG V B ν μ x = -curvIncrement a hG V B μ ν x := by
  rw [curvIncrement_apply, curvIncrement_apply, curv_antisymm a hG (expMul a B V) μ ν,
    curv_antisymm a hG V μ ν]
  simp only [D1]
  abel

variable {a}

omit [NeZero n] in
/-- `Θ_{μν}(x) ∈ 𝔤^c` when the configuration is in `G^c` and the form in `𝔤^c` on the bonds of
the plaquette `p_{μν}(x)`. -/
theorem curvIncrement_mem_lieC {V : Config N n} {B : Form1 N n} {μ ν : Fin 4} {x : Site n}
    (hV₁ : V μ x ∈ G.complexified) (hV₄ : V ν x ∈ G.complexified) (hB₁ : B μ x ∈ G.lieC)
    (hB₂ : B ν (x + unit n μ) ∈ G.lieC) (hB₃ : B μ (x + unit n ν) ∈ G.lieC)
    (hB₄ : B ν x ∈ G.lieC) : curvIncrement a hG V B μ ν x ∈ G.lieC := by
  set L := G.lieCSubmodule hG
  have hcurv : ∀ W : Config N n, curv a hG W μ ν x ∈ L := fun W =>
    L.smul_mem _ (proj_mem hG _)
  have hD1 : D1 a V B μ ν x ∈ L :=
    L.sub_mem (L.smul_mem _ (L.sub_mem (GaugeGroup.Ad_mem_lieC hG hV₁ hB₂) hB₄))
      (L.smul_mem _ (L.sub_mem (GaugeGroup.Ad_mem_lieC hG hV₄ hB₃) hB₁))
  exact L.sub_mem (L.sub_mem (hcurv _) (hcurv _)) hD1

/-- **`eq:curvature-product` on one plaquette**: `curvature_product` with the configuration in
`G^c` and the form in `𝔤^c` on the four bonds of the plaquette `p_{μν}(x)` only. -/
theorem norm_curvIncrement_sub_commutatorForm_le [NeZero N] (ha : a ≠ 0) {U : Config N n}
    {A : Form1 N n} {μ ν : Fin 4} {x : Site n} (hU₁ : U μ x ∈ G.complexified)
    (hU₂ : U ν (x + unit n μ) ∈ G.complexified) (hU₃ : U μ (x + unit n ν) ∈ G.complexified)
    (hU₄ : U ν x ∈ G.complexified) (hA₁ : A μ x ∈ G.lieC) (hA₂ : A ν (x + unit n μ) ∈ G.lieC)
    (hA₃ : A μ (x + unit n ν) ∈ G.lieC) (hA₄ : A ν x ∈ G.lieC) {m₀ m₁ ω : ℝ}
    (h1 : ‖A μ x‖ ≤ m₀) (h4 : ‖A ν x‖ ≤ m₀) (h2 : ‖Ad (U μ x) (A ν (x + unit n μ))‖ ≤ 2 * m₀)
    (h3 : ‖Ad (U ν x) (-A μ (x + unit n ν))‖ ≤ 2 * m₀)
    (hd1 : ‖Dfw a U μ (A ν) x‖ ≤ m₁) (hd2 : ‖Dfw a U ν (A μ) x‖ ≤ m₁)
    (hω : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ ω) (hω1 : ω ≤ 1 / 48) (hηm : ‖a‖ * m₀ ≤ 1 / 48) :
    ‖curvIncrement a hG U A μ ν x - commutatorForm A μ ν x‖ ≤
      Real.sqrt N * ‖a‖ *
        (6 * m₀ * m₁ + ‖a‖ * m₁ ^ 2 + 44 * m₀ ^ 3 + 24 * m₀ * (‖a‖⁻¹ ^ 2 * ω)) := by
  classical
  -- the configuration and the form, continued by `1` and `0` off `G^c` and `𝔤^c`
  obtain ⟨U', hU'm, eU⟩ : ∃ U' : Config N n, (∀ κ y, U' κ y ∈ G.complexified) ∧
      ∀ {κ y}, U κ y ∈ G.complexified → U' κ y = U κ y :=
    ⟨fun κ y => if U κ y ∈ G.complexified then U κ y else 1, fun κ y => by
      dsimp only
      split_ifs with h
      exacts [h, G.complexified.one_mem], fun h => by simp only [h, ↓reduceIte]⟩
  obtain ⟨A', hA'm, eA⟩ : ∃ A' : Form1 N n, (∀ κ y, A' κ y ∈ G.lieC) ∧
      ∀ {κ y}, A κ y ∈ G.lieC → A' κ y = A κ y :=
    ⟨fun κ y => if A κ y ∈ G.lieC then A κ y else 0, fun κ y => by
      dsimp only
      split_ifs with h
      exacts [h, (G.lieCSubmodule hG).zero_mem], fun h => by simp only [h, ↓reduceIte]⟩
  have hplaq : plaq U' μ ν x = plaq U μ ν x := by
    rw [plaq_eq, plaq_eq, eU hU₁, eU hU₂, eU hU₃, eU hU₄]
  have hexp : plaq (expMul a A' U') μ ν x = plaq (expMul a A U) μ ν x := by
    simp only [plaq_eq, expMul, eU hU₁, eU hU₂, eU hU₃, eU hU₄, eA hA₁, eA hA₂, eA hA₃, eA hA₄]
  have hDμ : Dfw a U' μ (A' ν) x = Dfw a U μ (A ν) x := by
    simp only [Dfw, eU hU₁, eA hA₂, eA hA₄]
  have hDν : Dfw a U' ν (A' μ) x = Dfw a U ν (A μ) x := by
    simp only [Dfw, eU hU₄, eA hA₃, eA hA₁]
  have key := curvature_product a hG ha U' hU'm A' hA'm μ ν x (m₀ := m₀) (m₁ := m₁) (ω := ω)
    (by rw [eA hA₁]; exact h1) (by rw [eA hA₄]; exact h4) (by rw [eU hU₁, eA hA₂]; exact h2)
    (by rw [eU hU₄, eA hA₃]; exact h3) (by rw [hDμ]; exact hd1) (by rw [hDν]; exact hd2)
    (by rw [hplaq]; exact hω) hω1 hηm
  have hD1 : D1 a U' A' μ ν x = D1 a U A μ ν x := by simp only [D1, hDμ, hDν]
  rw [curv, curv, hexp, hplaq, hD1, eA hA₁, eA hA₄] at key
  rw [curvIncrement_apply, commutatorForm_apply, curv, curv]
  exact key

end Increment

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete LatticePaths

variable {S : SeqDom} {hG : G.LieInput}

/-! ### Divergence forms of a `2`-form -/

/-- `‖D^*_U K‖ ≤ 3c` at `(μ, x)` when each of its three backward differences is at most `c`. -/
theorem norm_Ds2_le_three_mul [NeZero n] {a : ℂ} {U : Config N n} {K : Form2 N n} {μ : Fin 4}
    {x : Site n} {c : ℝ} (h : ∀ ν, ν ≠ μ → ‖Dbw a U ν (K ν μ) x‖ ≤ c) :
    ‖Ds2 a U K μ x‖ ≤ 3 * c := by
  have hsum : Ds2 a U K μ x = ∑ ν ∈ Finset.univ.erase μ, Dbw a U ν (K ν μ) x := by
    rw [Ds2, ← Finset.sum_filter, Finset.filter_ne' Finset.univ μ]
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun ν hν =>
    h ν (Finset.ne_of_mem_erase hν)).trans_eq ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- **The forms `(K, 0, -D*_U K)` of the second entry `0`** (Core `def:local-divergence-form`):
a `2`-form `K` with values in `𝔤^c` on the plaquettes of `X`, antisymmetric there, of the
supremum and the Hölder number at most `γ a_j⁻²` and with `‖D*_U K‖ ≤ γ a_j⁻³` at the interior
bonds of `X`. -/
theorem DivergenceFormsOn.of_form2 (S : SeqDom) {βd : ℝ}
    {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) {j : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) {K : Form2 N (SequenceAverages.N0 S)}
    (hmem : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lieC)
    (hskew : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K ν μ x = -K μ ν x)
    (hsup : sp S.L S.k j ^ 2 * sup2On S X K ≤ γ)
    (hholder : sp S.L S.k j ^ 2 * holder2On S X j U βd K ≤ γ)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k j ^ 3 * ‖Ds2 (aC S) U K μ x‖ ≤ γ) :
    DivergenceFormsOn S hG βd X U j γ 0 K 0 (-Ds2 (aC S) U K) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  set L := G.lieCSubmodule hG
  refine
    { K_mem := hmem
      ψ_mem := fun _ _ => L.zero_mem
      p_mem := fun μ x hI => ?_
      eq := fun μ x _ => by simp [D0, Dfw, Ad]
      K_sup := hsup
      K_holder := hholder
      ψ_sup := by rw [sup0On_zero, mul_zero]; exact hγ
      ψ_holder := by rw [holder0On_zero, mul_zero]; exact hγ
      p_sup := ?_
      K_skew := hskew }
  · change -Ds2 (aC S) U K μ x ∈ L
    refine L.neg_mem (L.sum_mem fun ν _ => ?_)
    split_ifs with hν
    · have hx := (hI.2 ν hν).1
      have hx' := (hI.2 ν hν).2
      exact L.smul_mem _ (L.sub_mem (GaugeGroup.Ad_mem_lieC_of_mem (hU.val_mem _)
        (hmem ν μ _ hν (plaqIn_swap hx'))) (hmem ν μ x hν (plaqIn_swap hx)))
    · exact L.zero_mem
  · have hbound : supInteriorOn S X (-Ds2 (aC S) U K) ≤ γ / sp S.L S.k j ^ 3 :=
      (supOn_le_iff (by positivity)).2 fun q hq => by
        show ‖(-Ds2 (aC S) U K) q.1 q.2‖ ≤ _
        rw [Pi.neg_apply, Pi.neg_apply, norm_neg, le_div_iff₀' (by positivity)]
        exact hp q.1 q.2 hq
    calc sp S.L S.k j ^ 3 * supInteriorOn S X (-Ds2 (aC S) U K)
        ≤ sp S.L S.k j ^ 3 * (γ / sp S.L S.k j ^ 3) := by gcongr
      _ = γ := by field_simp

/-! ### Hölder numbers from bounds of the transported differences -/

/-- **A Hölder number at the scale `j` from the transported differences**: if the difference at
two sites of the `ℓ¹`-distance `d` (in lattice units) is at most `d c₁ + c₀`, the Hölder number
is at most `L^j (c₁ + c₀)`. A difference over the distance `d ≥ 1` is weighed with
`(d/L^j)^{-β} ≤ L^j`. -/
theorem holderNormOn_le_of_norm_sub_le {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j : ℕ}
    {U : Config N n} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {f : ι → Site n → Mat}
    {P : ι → Site n → Site n → Prop} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h : ∀ i x x' (γ : List (Bond n)), P i x x' → x ≠ x' → Blocks.d1 x x' ≤ L ^ j →
      Transports.IsShortest x x' γ →
      ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ Blocks.d1 x x' * c₁ + c₀) :
    holderNormOn L j U β f P ≤ (L : ℝ) ^ j * (c₁ + c₀) := by
  refine (holderNormOn_le_iff (by positivity)).2 fun i x x' γ hP hne hd hγ => ?_
  have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hd1 : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hdL : (Blocks.d1 x x' : ℝ) ≤ (L : ℝ) ^ j := by exact_mod_cast hd
  -- `(d/L^j)^{-β} d ≤ L^j`, hence also `(d/L^j)^{-β} ≤ L^j`
  have hfl := WalkFamilies.holder_factor_len hd0 hdL hβ0 hβ1
  have hF0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) :=
    Real.rpow_nonneg (by positivity) _
  have hF : ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) ≤ (L : ℝ) ^ j :=
    (le_mul_of_one_le_right hF0 hd1).trans hfl
  calc ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖
      ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * (Blocks.d1 x x' * c₁ + c₀) :=
        mul_le_mul_of_nonneg_left (h i x x' γ hP hne hd hγ) hF0
    _ = ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * Blocks.d1 x x' * c₁ +
          ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * c₀ := by ring
    _ ≤ (L : ℝ) ^ j * c₁ + (L : ℝ) ^ j * c₀ := by gcongr
    _ = (L : ℝ) ^ j * (c₁ + c₀) := by ring

/-! ### The commutator form at the pairs of a Hölder number -/

/-- The four bonds of a plaquette with its corners in `R`. -/
theorem bondsOf_of_plaqIn {m : ℕ} {R : Set (Site m)} {μ ν : Fin 4} {x : Site m}
    (h : PlaqIn R μ ν x) :
    x ∈ bondsOf R μ ∧ x + unit m μ ∈ bondsOf R ν ∧ x + unit m ν ∈ bondsOf R μ ∧
      x ∈ bondsOf R ν :=
  ⟨⟨h.1, h.2.1⟩, ⟨h.2.1, h.2.2.2⟩, ⟨h.2.2.1, by rw [add_right_comm]; exact h.2.2.2⟩,
    ⟨h.1, h.2.2.1⟩⟩

/-- The four bonds of a plaquette in a set of sites are bonds of the set. -/
theorem _root_.CoreLean.LatticePaths.PlaqIn.mem_bondsOf_of_plaqBond {m : ℕ} [NeZero m]
    {R : Set (Site m)} {μ ν κ : Fin 4} {x z : Site m} (hx : PlaqIn R μ ν x)
    (hz : RetainedUnit.PlaqBond μ ν x κ z) : z ∈ bondsOf R κ := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bondsOf_of_plaqIn hx
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [b₁, b₂, b₃, b₄]

/-- **The curvature at the small plaquettes of a set** (Core, the proof of
`lem:current-plaquettes`), in units of a scale `a`: if `U` has values in `G` on the bonds of `R` and
its plaquettes there are within `δ (η/a)²` of `1`, then `a²‖F(U)(p)‖ ≤ √N δ` for `p` in `R`. -/
theorem sq_mul_norm_curv_le_of_plaqBoundHS {m : ℕ} [NeZero m] [NeZero N] (hG : G.LieInput)
    {U : Config N m} {R : Set (Site m)} {η a δ : ℝ} (hη : 0 < η) (ha : 0 < a)
    (hU : ∀ μ, ∀ x ∈ bondsOf R μ, U μ x ∈ G.carrier)
    (hP : BlockHolonomies.PlaqBoundHS U R (δ * (η / a) ^ 2)) {μ ν : Fin 4} {x : Site m}
    (hx : PlaqIn R μ ν x) : a ^ 2 * ‖curv (η : ℂ) hG U μ ν x‖ ≤ Real.sqrt N * δ := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bondsOf_of_plaqIn hx
  exact sq_mul_norm_curv_le hG hη ha
    (plaq_mem_carrier_of_bonds (hU _ _ b₁) (hU _ _ b₂) (hU _ _ b₃) (hU _ _ b₄)) (hP μ ν x hx)

/-- A form with `a_j‖B‖_{∞,X} ≤ ρ` is at most `ρ/a_j` on each bond of `X`. -/
theorem norm_le_div_of_sp_mul_sup1On_le {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {B : Form1 N (SequenceAverages.N0 S)} {ρ : ℝ} (hB : sp S.L S.k j * sup1On S X B ≤ ρ)
    {κ : Fin 4} {y : Site (SequenceAverages.N0 S)} (hy : y ∈ bondsOf (fineSet S X) κ) :
    ‖B κ y‖ ≤ ρ / sp S.L S.k j := by
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  exact (le_div_iff₀' hs).2 ((mul_le_mul_of_nonneg_left (norm_le_sup1On S B hy) hs.le).trans hB)

variable [NeZero N] {j : ℕ} {B : Form1 N (SequenceAverages.N0 S)} {ρ : ℝ}

/-- **The plaquette at a site between the two sites of a Hölder pair of a `2`-form** lies in `X`
(the cell of the component at that site lies in the box of the pair). -/
theorem plaqIn_of_pairBox {X : Set (Tor (ellT S.L S.mT))} {μ ν : Fin 4}
    {x x' p : Site (SequenceAverages.N0 S)} (hp : Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x')
    (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S)
    (hbox : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X) :
    PlaqIn (fineSet S X) μ ν p := by
  have mem : ∀ o ∈ squareOffsets μ ν,
      p + (fun κ => ((o κ : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ fineSet S X := fun o ho =>
    hbox (pairBox_offset S (squareOffsets_nonempty μ ν) ho hp hn)
  have e0 : (p + fun κ => (((0 : Fin 4 → ℤ) κ : ℤ) : ZMod (SequenceAverages.N0 S))) = p := by
    funext κ; simp
  have e2 : (fun κ => (((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) κ : ℤ) :
      ZMod (SequenceAverages.N0 S))) = unit _ μ + unit _ ν := by
    rw [← unit_eq_single, ← unit_eq_single]; funext κ; simp
  have m0 := mem 0 (by simp [squareOffsets])
  have m1 := mem (Pi.single μ 1) (by simp [squareOffsets])
  have m2 := mem (Pi.single ν 1) (by simp [squareOffsets])
  have m3 := mem (Pi.single μ 1 + Pi.single ν 1) (by simp [squareOffsets])
  rw [e0] at m0
  rw [unit_eq_single] at m1 m2
  rw [e2, ← add_assoc] at m3
  exact ⟨m0, m1, m2, m3⟩

/-- **`a_j²‖i[B, B]‖^{(j)}_{β,X} ≤ 4ρ²`** for a form `B` of the two numbers `ρ` with respect to a
`G`-field `U`: at two sites of the `ℓ¹`-distance `δ = a₀d`, transported by `U`, the commutator
differs by at most `4δρ²a_j⁻³`, the differences of `B` being summed along the path. -/
theorem sq_mul_holder2On_commutatorForm_le {X : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} (hV : LatticeKappa.IsGField G V) (hjk : j ≤ S.k)
    (hB1 : sp S.L S.k j * sup1On S X B ≤ ρ) (hB2 : sp S.L S.k j ^ 2 * supGradOn S X V B ≤ ρ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    sp S.L S.k j ^ 2 * holder2On S X j V β (commutatorForm B) ≤ 4 * ρ ^ 2 := by
  set s := sp S.L S.k j with hs_def
  have ha := a0_pos S
  have hs : 0 < s := Lattices.sp_pos S.Lpos j
  have hLs : a0 S * (S.L : ℝ) ^ j = s := by simp only [hs_def, sp, a0]; ring
  have hρ0 : 0 ≤ ρ := (mul_nonneg hs.le (supOn_nonneg fun _ => norm_nonneg _)).trans hB1
  have pB : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖B κ y‖ ≤ ρ / s := fun _ _ hy =>
    norm_le_div_of_sp_mul_sup1On_le hB1 hy
  have hg : a0 S * supGradOn S X V B ≤ a0 S * (ρ / s ^ 2) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hB2) ha.le
  have hH : holder2On S X j V β (commutatorForm B) ≤
      (S.L : ℝ) ^ j * (4 * (ρ / s) * (a0 S * (ρ / s ^ 2)) + 0) := by
    refine holderNormOn_le_of_norm_sub_le hβ0 hβ1 le_rfl (by positivity)
      fun i x x' γ hP _ hd hγ => ?_
    obtain ⟨μ, ν⟩ := i
    obtain ⟨-, hbox⟩ := hP
    have hn := fourD1_lt S hjk hd
    have hO := squareOffsets_nonempty μ ν
    have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := by simp [squareOffsets]
    have Lμ := ladderIn_of_pairBox S hO h0 (o := Pi.single μ 1) (by simp [squareOffsets]) hγ hn
      hbox
    have Lν := ladderIn_of_pairBox S hO h0 (o := Pi.single ν 1) (by simp [squareOffsets]) hγ hn
      hbox
    rw [unit_eq_single] at Lμ Lν
    have hx := plaqIn_of_pairBox (p := x) (by rw [Transports.d1_self, zero_add]) hn hbox
    have hx' := plaqIn_of_pairBox (p := x') (by rw [Transports.d1_self, add_zero]) hn hbox
    have dμ := path_difference_le S V hV B hγ.1 Lμ
    have dν := path_difference_le S V hV B hγ.1 Lν
    rw [hγ.2.1, hγ.2.2] at dμ dν
    have hδ : a0 S * (Blocks.d1 x x' : ℕ) * supGradOn S X V B ≤
        (Blocks.d1 x x' : ℝ) * (a0 S * (ρ / s ^ 2)) := by
      rw [mul_right_comm, mul_comm]
      exact mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
    change ‖Ad (V.hol γ) (commutatorForm B μ ν x') - commutatorForm B μ ν x‖ ≤ _
    rw [Ad_commutatorForm, commutatorForm_apply, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
    refine (norm_commutator_sub_commutator_le ?_ ?_ (pB _ _ (bondsOf_of_plaqIn hx).1)
      (pB _ _ (bondsOf_of_plaqIn hx).2.2.2) (dμ.trans hδ) (dν.trans hδ)).trans_eq (by ring)
    · rw [GaugeGroup.opNorm_Ad (hV.hol_mem γ)]; exact pB _ _ (bondsOf_of_plaqIn hx').1
    · rw [GaugeGroup.opNorm_Ad (hV.hol_mem γ)]; exact pB _ _ (bondsOf_of_plaqIn hx').2.2.2
  calc s ^ 2 * holder2On S X j V β (commutatorForm B)
      ≤ s ^ 2 * ((S.L : ℝ) ^ j * (4 * (ρ / s) * (a0 S * (ρ / s ^ 2)) + 0)) := by gcongr
    _ = 4 * ρ ^ 2 * (a0 S * (S.L : ℝ) ^ j / s) := by field_simp; ring
    _ = 4 * ρ ^ 2 := by rw [hLs, div_self hs.ne', mul_one]

end RetainedSmallField

end CoreLean
