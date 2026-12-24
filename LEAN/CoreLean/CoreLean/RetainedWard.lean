/-
`lem:ward` of BALABAN_CORE.tex (`caba3218c234`, line 8423) on the objects of the core: the configurations take values in
`M_N(ℂ)` with the operator norm, the Lie algebra is the core's `𝔤` of a gauge group `G` (`GaugeGroup.lie`), its
complexification `𝔤^c = 𝔤 ⊕ i𝔤` (`GaugeGroup.lieCSubmodule`), and the invariance assumed is the invariance under the
gauge transformations with values in `G`. The identities are those of `WardIdentities.lean`, the complex invariance is
`WardComplex.complex_invariance`, and the triviality of the centre of `𝔤` gives the hypothesis `Perfect`
(`𝔤^c = [𝔤^c, 𝔤^c]`) through `WardCentre.HermLie.perfect`.

The function `E` is analytic on a ball about the trivial configuration (the core's "holomorphic"; in finite dimension
the two notions agree by the Cauchy formula in several variables, which Mathlib does not have). The configurations
are functions on a finite set of bonds `Bd` with ends `b₋ = mn b`, `b₊ = pl b` in a finite set `St`, which contains
the bonds of a finite subset of `T^{(j)}` and the graphs of `prop:near-derivatives`(iii).
-/
module

public import CoreLean.WardCentre
public import CoreLean.WardComplex
public import CoreLean.Algebra
public import CoreLean.OpNorm

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedWard

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N}

/-- `𝔤` as a real subspace of `M_N(ℂ)` (`def:group`(i), `lem:lie-algebra`). -/
def lieReal (hG : G.LieInput) : Submodule ℝ Mat where
  carrier := G.lie
  add_mem' ha hb := hG.add_mem _ ha _ hb
  zero_mem' := G.zero_mem_lie
  smul_mem' c x hx := by
    have h := G.smul_mem_lie hx c
    rwa [Complex.coe_smul] at h

lemma mem_lieReal (hG : G.LieInput) {x : Mat} : x ∈ lieReal hG ↔ x ∈ G.lie := Iff.rfl

/-- The decomposition `X = μ + iν`, `μ, ν ∈ 𝔤`, of an element of `𝔤^c`, with `‖μ‖, ‖ν‖ ≤ ‖X‖`. -/
lemma decomp {X : Mat} (hX : X ∈ G.lieC) :
    ∃ μ ∈ G.lie, ∃ ν ∈ G.lie, X = μ + Complex.I • ν ∧ ‖μ‖ ≤ ‖X‖ ∧ ‖ν‖ ≤ ‖X‖ := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  refine ⟨A, hA, B, hB, rfl, ?_, ?_⟩
  · -- `A = (X + X^*)/2`
    have e : A = (2 : ℂ)⁻¹ • ((A + Complex.I • B) + (A + Complex.I • B)ᴴ) := by
      rw [conjTranspose_add, conjTranspose_smul, hA.1, hB.1, Complex.star_def, Complex.conj_I]
      module
    calc ‖A‖ = ‖(2 : ℂ)⁻¹ • ((A + Complex.I • B) + (A + Complex.I • B)ᴴ)‖ := by rw [← e]
      _ ≤ ‖(2 : ℂ)⁻¹‖ * (‖A + Complex.I • B‖ + ‖(A + Complex.I • B)ᴴ‖) :=
          (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      _ = ‖A + Complex.I • B‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]; norm_num; ring
  · -- `B = (X - X^*)/(2i)`
    have e : B = (2 * Complex.I)⁻¹ • ((A + Complex.I • B) - (A + Complex.I • B)ᴴ) := by
      rw [conjTranspose_add, conjTranspose_smul, hA.1, hB.1, Complex.star_def, Complex.conj_I]
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 := inv_mul_cancel₀ (by simp)
      rw [show A + Complex.I • B - (A + -Complex.I • B) = (2 * Complex.I) • B by module, smul_smul, hI,
        one_smul]
    calc ‖B‖ = ‖(2 * Complex.I)⁻¹ • ((A + Complex.I • B) - (A + Complex.I • B)ᴴ)‖ := by rw [← e]
      _ ≤ ‖(2 * Complex.I)⁻¹‖ * (‖A + Complex.I • B‖ + ‖(A + Complex.I • B)ᴴ‖) :=
          (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
      _ = ‖A + Complex.I • B‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]; simp; ring

/-- The trivial centre of `𝔤`. -/
def TrivialCentre (G : GaugeGroup N) : Prop := ∀ x ∈ G.lie, (∀ y ∈ G.lie, x * y = y * x) → x = 0

/-- `𝔤` with a trivial centre as the data `HermLie` of `WardCentre.lean`. -/
def hermLie (hG : G.LieInput) (hc : TrivialCentre G) : Ward.HermLie (Fin N) where
  g := lieReal hG
  herm x hx := hx.1
  lie x hx y hy := by
    have h := hG.bracket_mem _ hy _ hx
    have e : (-Complex.I) • (x * y - y * x) = Complex.I • (y * x - x * y) := by module
    rw [e]; exact h
  centre x hx h := hc x hx h

/-- `span_ℂ 𝔤 = 𝔤^c`. -/
lemma span_lieReal (hG : G.LieInput) :
    Submodule.span ℂ ((lieReal hG : Set Mat)) = GaugeGroup.lieCSubmodule hG := by
  apply le_antisymm
  · refine Submodule.span_le.mpr fun x hx => GaugeGroup.lie_subset_lieC hx
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span hA)
      (Submodule.smul_mem _ _ (Submodule.subset_span hB))

/-- The triviality of the centre gives `𝔤^c = [𝔤^c, 𝔤^c]`. -/
theorem perfect_of_trivialCentre (hG : G.LieInput) (hc : TrivialCentre G) :
    ∀ v ∈ GaugeGroup.lieCSubmodule hG, v ∈ Submodule.span ℂ
      {w | ∃ a ∈ GaugeGroup.lieCSubmodule hG, ∃ c ∈ GaugeGroup.lieCSubmodule hG, w = a * c - c * a} := by
  have h := (hermLie hG hc).perfect
  have e : (hermLie hG hc).gc = GaugeGroup.lieCSubmodule hG := span_lieReal hG
  rw [e] at h
  exact h

/-- `(e^{X})⁻¹ = e^{-X}` in `GL(N, ℂ)`. -/
lemma expU_inv_val (X : Mat) : ((expU X)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val = exp (-X) := by
  have h1 : (expU X : Mat) * exp (-X) = 1 := by
    show exp X * exp (-X) = 1
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  calc ((expU X)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val
      = ((expU X)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val * ((expU X : Mat) * exp (-X)) := by
        rw [h1, mul_one]
    _ = exp (-X) := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The real invariance of `WardComplex.lean` from the invariance under the gauge transformations with values in
`G`. -/
lemma hreal_of_gauge {Bd St : Type*} [Fintype Bd] [Fintype St] (mn pl : Bd → St) (hG : G.LieInput)
    (E : (Bd → Mat) → ℂ) {ρ : ℝ}
    (hinv : ∀ (u : St → G.carrier) (U : Bd → Mat), U ∈ Metric.ball 1 ρ →
      (fun b => ((u (mn b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * U b *
        (((u (pl b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) ∈ Metric.ball 1 ρ →
      E (fun b => ((u (mn b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * U b *
        (((u (pl b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) = E U) :
    ∀ (U : Bd → Mat) (l : St → Mat), (∀ x, l x ∈ lieReal hG) → U ∈ Metric.ball 1 ρ →
      Ward.gauge mn pl l U ∈ Metric.ball 1 ρ → E (Ward.gauge mn pl l U) = E U := by
  intro U l hl hU hgU
  have hmem : ∀ x, expU (Complex.I • l x) ∈ G.carrier := fun x => by
    have := (hl x).2 1
    simpa using this
  set u : St → G.carrier := fun x => ⟨expU (Complex.I • l x), hmem x⟩
  have e : (fun b => ((u (mn b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * U b *
      (((u (pl b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) =
      Ward.gauge mn pl l U := by
    funext b
    simp only [u, Ward.gauge, expU_inv_val]
    rfl
  rw [← e] at hgU ⊢
  exact hinv u U hU hgU

/-- **`lem:ward`** on the objects of the core. Let `E` be analytic on a ball about the trivial configuration of the
configurations on the bonds `Bd` with values in `M_N(ℂ)`, invariant under the gauge transformations with values in `G`,
and `E^{(n)} = D^nF(0)`, `F(B) = E(e^{iB})`. Then `E` is invariant under the complex gauge transformations `e^{iλ}` near
`id`, `λ` with values in `𝔤^c`, and for `λ` with values in `𝔤^c`, `dλ(b) = λ(b₊) - λ(b₋)`,
`δ_λB(b) = i[λ(b₋), B(b)] - ½i[B(b), dλ(b)]`:
(i) `⟨E^{(1)}, i[λ(b₋), B₁(b)]⟩ = ⟨E^{(2)}, dλ, B₁⟩ + ½⟨E^{(1)}, i[B₁, dλ]⟩` for the fields `B₁` with values in `𝔤^c`;
(ii) if the centre of `𝔤` is trivial, `E^{(1)} = 0` on the unit fields and `⟨E^{(2)}, dλ, B₁⟩ = 0`;
(iii) if the centre of `𝔤` is trivial, `eq:ward-three` for unit fields, and `eq:ward-four` for unit fields. -/
theorem retained_ward [NeZero N] (hG : G.LieInput) {Bd St : Type*} [Fintype Bd] [Fintype St] (mn pl : Bd → St)
    (E : (Bd → Mat) → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hE : AnalyticOnNhd ℂ E (Metric.ball 1 ρ))
    (hinv : ∀ (u : St → G.carrier) (U : Bd → Mat), U ∈ Metric.ball 1 ρ →
      (fun b => ((u (mn b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * U b *
        (((u (pl b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) ∈ Metric.ball 1 ρ →
      E (fun b => ((u (mn b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) * U b *
        (((u (pl b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) = E U) :
    let gc := GaugeGroup.lieCSubmodule hG
    let D : (n : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin n => Bd → Mat) ℂ :=
      fun n => iteratedFDeriv ℂ n (E ∘ Ward.expI) 0
    let dl : (St → Mat) → Bd → Mat := fun l b => l (pl b) - l (mn b)
    let com : Mat → Mat → Mat := fun a c => a * c - c * a
    let δ : (St → Mat) → (Bd → Mat) → Bd → Mat := fun l B b =>
      Complex.I • com (l (mn b)) (B b) - (2 : ℂ)⁻¹ • Complex.I • com (B b) (dl l b)
    let cc : (St → Mat) → (Bd → Mat) → (Bd → Mat) → Bd → Mat := fun l u v b => com (u b) (com (v b) (dl l b))
    (∃ ε > 0, ∀ (B : Bd → Mat) (l : St → Mat), (∀ x, l x ∈ gc) → ‖B‖ < ε → ‖l‖ < ε →
      E (Ward.gauge mn pl l (Ward.expI B)) = E (Ward.expI B)) ∧
    (∀ (l : St → Mat), (∀ x, l x ∈ gc) → ∀ B₁ : Bd → Mat, (∀ b, B₁ b ∈ gc) →
      D 1 (fun _ b => Complex.I • com (l (mn b)) (B₁ b)) =
        D 2 ![dl l, B₁] + 1 / 2 * D 1 (fun _ b => Complex.I • com (B₁ b) (dl l b))) ∧
    (TrivialCentre G → (∀ B : Bd → Mat, (∀ b, B b ∈ gc) → D 1 (fun _ => B) = 0) ∧
      ∀ (l : St → Mat), (∀ x, l x ∈ gc) → ∀ B₁ : Bd → Mat, (∀ b, B₁ b ∈ gc) → D 2 ![dl l, B₁] = 0) ∧
    (TrivialCentre G → ∀ (l : St → Mat), (∀ x, l x ∈ gc) → ∀ B₁ B₂ : Bd → Mat, (∀ b, B₁ b ∈ gc) →
      (∀ b, B₂ b ∈ gc) → D 3 ![B₁, B₂, dl l] = D 2 ![B₁, δ l B₂] + D 2 ![B₂, δ l B₁]) ∧
    (∀ (l : St → Mat), (∀ x, l x ∈ gc) → ∀ B₁ B₂ B₃ : Bd → Mat, (∀ b, B₁ b ∈ gc) → (∀ b, B₂ b ∈ gc) →
      (∀ b, B₃ b ∈ gc) → D 4 ![B₁, B₂, B₃, dl l] =
        D 3 ![B₁, B₂, δ l B₃] + D 3 ![B₁, B₃, δ l B₂] + D 3 ![B₂, B₃, δ l B₁] +
          1 / 12 * (D 2 ![B₁, cc l B₂ B₃ + cc l B₃ B₂] + D 2 ![B₂, cc l B₁ B₃ + cc l B₃ B₁] +
            D 2 ![B₃, cc l B₁ B₂ + cc l B₂ B₁])) := by
  intro gc D dl com δ cc
  have hdec : ∀ v ∈ gc, ∃ μ ∈ lieReal hG, ∃ ν ∈ lieReal hG,
      v = μ + Complex.I • ν ∧ ‖μ‖ ≤ 1 * ‖v‖ ∧ ‖ν‖ ≤ 1 * ‖v‖ := fun v hv => by
    obtain ⟨μ, hμ, ν, hν, e, h1, h2⟩ := decomp hv
    exact ⟨μ, hμ, ν, hν, e, by rwa [one_mul], by rwa [one_mul]⟩
  have hreal := hreal_of_gauge mn pl hG E hinv
  have gc_lie : ∀ a ∈ gc, ∀ c ∈ gc, a * c - c * a ∈ gc := fun a ha c hc =>
    GaugeGroup.commutator_mem_lieC hG ha hc
  set W := Ward.WardData.ofReal mn pl (lieReal hG) gc gc_lie zero_le_one hdec E hρ hE hreal
  refine ⟨Ward.complex_invariance mn pl (lieReal hG) gc zero_le_one hdec E hρ hE hreal,
    fun l hl B₁ hB₁ => W.ward_i l hl B₁ hB₁, fun hc => ⟨fun B hB => W.D1_eq_zero ?_ B hB,
      fun l hl B₁ hB₁ => W.ward_ii ?_ l hl B₁ hB₁⟩, fun hc l hl B₁ B₂ hB₁ hB₂ =>
      W.ward_three ?_ l hl B₁ B₂ hB₁ hB₂, fun l hl B₁ B₂ B₃ hB₁ hB₂ hB₃ => W.ward_four l hl B₁ B₂ B₃ hB₁ hB₂ hB₃⟩
  all_goals exact perfect_of_trivialCentre hG hc

end RetainedWard
end CoreLean

end
