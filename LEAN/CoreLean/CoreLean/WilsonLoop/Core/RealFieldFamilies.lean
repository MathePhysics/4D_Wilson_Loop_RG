module

public import CoreLean.ParamFinalJ
public import CoreLean.RealWalkFamiliesII
public import CoreLean.WilsonLoop.Core.WalkKindsAdjoint

/-!
# The real versions of the walk families of the fields with parameters

Core, `prop:parameter-field`(i), with `lem:real-walk-families`(ii): the three families of `H`, `H₀`, and `G̃` have the properties from which the function with parameters is constructed also in their real versions, and then their terms are real at a real quadruple.

* `WalkFamilies.AreFieldFamilies`: the properties of the three families which `parameter_field_uniform` asks for.
* `WalkFamilies.AreFieldFamilies.real`: **the real versions have them**.
* `WalkFamilies.realTerm_mem_lie`: **the terms of a real version map the objects with values in `𝔤` to such objects** at a real quadruple.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators ConjAlgebra

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The projection onto `𝔤^c` commutes with the adjoint. -/
theorem piProj_conjTranspose (hG : G.LieInput) (X : Mat) : piProj hG Xᴴ = (piProj hG X)ᴴ := by
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one, star_ofNat]
  have hII : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
    rw [star_div₀, star_neg, star_ofNat, show star Complex.I = -Complex.I from Complex.conj_I, neg_neg]
  obtain ⟨A, hA⟩ : ∃ A : Mat, A = (1 / 2 : ℂ) • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Mat, B = (-Complex.I / 2) • (X - Xᴴ) := ⟨_, rfl⟩
  have hA' : Aᴴ = A := by
    rw [hA, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, hhalf, add_comm]
  have hB' : Bᴴ = B := by
    rw [hB, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hII]
    module
  have hX : X = A + Complex.I • B := by
    rw [hA, hB, smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
    module
  have hXs : Xᴴ = A - Complex.I • B := by
    rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB', show star Complex.I = -Complex.I from Complex.conj_I]
    module
  have h₁ : (piProj hG A)ᴴ = piProj hG A := (GaugeGroup.mem_lie_iff.1 (proj_mem_lie hG hA')).2
  have h₂ : (piProj hG B)ᴴ = piProj hG B := (GaugeGroup.mem_lie_iff.1 (proj_mem_lie hG hB')).2
  rw [hXs, sub_eq_add_neg, ← neg_smul, proj_add, proj_smul, hX, proj_add, proj_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h₁, h₂,
    show star Complex.I = -Complex.I from Complex.conj_I]

omit [NeZero N] in
/-- The compression of the `1`-forms commutes with the adjoint. -/
theorem piF1_formConj (hG : G.LieInput) (β : ℝ) (Ω : Set Fine) (A : Forms) :
    piF1 hG Ω ((formConj hG S β).star A) = (formConj hG S β).star (piF1 hG Ω A) := by
  funext μ x
  change (bondsOf Ω μ).indicator (fun x ↦ piProj hG (A μ x)ᴴ) x = ((bondsOf Ω μ).indicator (fun x ↦ piProj hG (A μ x)) x)ᴴ
  by_cases hx : x ∈ bondsOf Ω μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact piProj_conjTranspose hG (A μ x)
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Matrix.conjTranspose_zero]

/-- **The properties of the three families of `prop:parameter-field`(i)** from which the function with parameters is constructed (`parameter_field_uniform`): they are families of walk terms on `𝔔_X`, their values lie in `𝔤^c` and vanish outside the first cube of the walk, the first radii are zero, the terms of `H` and `H₀` read the data at the last cube, and those of `G̃` read a source in divergence form through its current, at the last cube. -/
structure AreFieldFamilies (hG : G.LieInput) (β B δ ccube cE γ : ℝ) (RX : ℕ) {IH I0 IT : Type}
    (ωH : IH → RWalk hD RW) (bH : IH → ℝ) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] Forms)
    (ω0 : I0 → RWalk hD RW) (b0 : I0 → ℝ) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] Forms)
    (ωT : IT → RWalk hD RW) (bT : IT → ℝ) (KT : IT → Quad S N → Src →L[ℂ] Forms) : Prop where
  famH : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) B (-1) δ ωH bH KH
  lieH : LieValued G KH
  firstH : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0
  radiusH : ∀ i, (ωH i).first.2 = 0
  readH : ∀ j Φ (f f' : LBond S → Mat), (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f'
  fam0 : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) B (-1) δ ω0 b0 K0
  lie0 : LieValued G K0
  first0 : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0
  radius0 : ∀ i, (ω0 i).first.2 = 0
  read0 : ∀ j Φ (f f' : LBond S → Mat), (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f'
  famT : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) B 1 δ ωT bT KT
  lieT : LieValued G KT
  firstT : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0
  radiusT : ∀ i, (ωT i).first.2 = 0
  lastT : ∀ i, (ωT i).last.2 = 0
  factor : ∃ K' : IT → Quad S N → Forms →L[ℂ] Forms,
    (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
      ∀ i Φ (Ω : Set Fine), (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ

section Real

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (N := N) (S := S) E₁} {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- The values of the terms of the real version at a bond. -/
theorem realTerm_formConj_apply (hG : G.LieInput) (β : ℝ) (c₁ : κ₁.ConjStr) (ι : I) (Φ : Quad S N) (f : E₁) (μ : Fin 4) (x : Fine) :
    realTerm c₁ (formConj hG S β) K ι Φ f μ x = (1 / 2 : ℂ) • (K ι Φ f μ x + (K ι Φ.conj (c₁.star f) μ x)ᴴ) := rfl

omit [NeZero N] in
/-- The values of the real version lie in `𝔤^c`. -/
theorem LieValued.realTerm (hG : G.LieInput) (β : ℝ) (c₁ : κ₁.ConjStr) (hK : LieValued G K) : LieValued G (realTerm c₁ (formConj hG S β) K) := fun ι Φ f μ x ↦ by
  rw [realTerm_formConj_apply]
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem (hK ι Φ f μ x) (CoreLean.GaugeGroup.conjTranspose_mem_lieC (hK ι Φ.conj (c₁.star f) μ x)))

omit [NeZero N] in
/-- **The terms of a real version are real at a real quadruple** (Core, `lem:real-walk-families`(ii)). -/
theorem realTerm_mem_lie (hG : G.LieInput) (β : ℝ) (c₁ : κ₁.ConjStr) (hK : LieValued G K) (ι : I) {Φ : Quad S N} (hΦ : Φ.conj = Φ) {f : E₁} (hf : c₁.star f = f) (μ : Fin 4) (x : Fine) :
    realTerm c₁ (formConj hG S β) K ι Φ f μ x ∈ G.lie := by
  refine GaugeGroup.mem_lie_iff.2 ⟨LieValued.realTerm hG β c₁ hK ι Φ f μ x, ?_⟩
  rw [realTerm_formConj_apply, hΦ, hf, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm, star_div₀, star_one, star_ofNat]

omit [NeZero N] in
/-- The values of the real version vanish where those of the family do. -/
theorem realTerm_apply_eq_zero (hG : G.LieInput) (β : ℝ) (c₁ : κ₁.ConjStr) (ι : I) (Φ : Quad S N) (f : E₁) (μ : Fin 4) (x : Fine) (h : ∀ Φ f, K ι Φ f μ x = 0) :
    realTerm c₁ (formConj hG S β) K ι Φ f μ x = 0 := by
  rw [realTerm_formConj_apply, h, h, Matrix.conjTranspose_zero, add_zero, smul_zero]

end Real

variable {hG : G.LieInput} {β B δ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}

/-- The families on smaller local domains. -/
theorem AreFieldFamilies.mono {ccube' cE' γ' : ℝ} (h : AreFieldFamilies hG β B δ ccube cE γ RX ωH bH KH ω0 b0 K0 ωT bT KT) (hc : ccube' ≤ ccube) (hE : cE' ≤ cE) (hγ : γ' ≤ γ) :
    AreFieldFamilies hG β B δ ccube' cE' γ' RX ωH bH KH ω0 b0 K0 ωT bT KT :=
  have hsub : ∀ q r, QXT (hM := hM) (hR := hR) (N := N) G ccube' cE' RX γ' β q r ⊆ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r := fun q r ↦ QXT_sub G hc hE hγ RX β q r
  { h with
    famH := h.famH.mono hsub
    fam0 := h.fam0.mono hsub
    famT := h.famT.mono hsub }

/-- **The real versions of the three families have the same properties** (Core, `prop:parameter-field`(i) with `lem:real-walk-families`(ii)): the same walks, numbers, and constants, the same supports, and the same dependence on the data; a term of `G̃` depends on a source through its current, since the current of the adjoint of a source is the adjoint of its current. -/
theorem AreFieldFamilies.real (h : AreFieldFamilies hG β B δ ccube cE γ RX ωH bH KH ω0 b0 K0 ωT bT KT) :
    AreFieldFamilies hG β B δ ccube cE γ RX ωH bH (realTerm (dataConj hG S) (formConj hG S β) KH) ω0 b0 (realTerm (dataConj hG S) (formConj hG S β) K0)
      ωT bT (realTerm (sourceConj hG S β) (formConj hG S β) KT) where
  famH := real_family hG _ _ (fieldKind1_isBlockNorm β) (fieldKind1_isSeminormKind β) (QXT_conj G) h.famH
  lieH := LieValued.realTerm hG β _ h.lieH
  firstH i Φ f μ x hx := realTerm_apply_eq_zero hG β _ i Φ f μ x fun Φ f ↦ h.firstH i Φ f μ x hx
  radiusH := h.radiusH
  readH j Φ f f' hf := by
    rw [realTerm_apply, realTerm_apply, h.readH j Φ f f' hf, h.readH j Φ.conj ((dataConj hG S).star f) ((dataConj hG S).star f') fun c hc ↦ congrArg Matrix.conjTranspose (hf c hc)]
  fam0 := real_family hG _ _ (fieldKind1_isBlockNorm β) (fieldKind1_isSeminormKind β) (QXT_conj G) h.fam0
  lie0 := LieValued.realTerm hG β _ h.lie0
  first0 i Φ f μ x hx := realTerm_apply_eq_zero hG β _ i Φ f μ x fun Φ f ↦ h.first0 i Φ f μ x hx
  radius0 := h.radius0
  read0 j Φ f f' hf := by
    rw [realTerm_apply, realTerm_apply, h.read0 j Φ f f' hf, h.read0 j Φ.conj ((dataConj hG S).star f) ((dataConj hG S).star f') fun c hc ↦ congrArg Matrix.conjTranspose (hf c hc)]
  famT := real_family hG _ _ (fieldKind1_isBlockNorm β) (fieldKind1_isSeminormKind β) (QXT_conj G) h.famT
  lieT := LieValued.realTerm hG β _ h.lieT
  firstT i Φ f μ x hx := realTerm_apply_eq_zero hG β _ i Φ f μ x fun Φ f ↦ h.firstT i Φ f μ x hx
  radiusT := h.radiusT
  lastT := h.lastT
  factor := by
    obtain ⟨K', hK', hΩ⟩ := h.factor
    refine ⟨realTerm (formConj hG S β) (formConj hG S β) K', fun i Φ ↦ ?_, fun i Φ Ω hi ↦ ?_⟩
    · refine ContinuousLinearMap.ext fun s ↦ ?_
      have h₁ : KT i Φ s = K' i Φ (fSource Φ.U s) := by rw [hK']; rfl
      have h₂ : KT i Φ.conj ((sourceConj hG S β).star s) = K' i Φ.conj (fSource (conjCfg Φ.U) ((sourceConj hG S β).star s)) := by rw [hK']; rfl
      rw [realTerm_apply, h₁, h₂, fSource_sourceConj]
      exact (realTerm_apply (formConj hG S β) (formConj hG S β) K' i Φ (fSource Φ.U s)).symm
    · refine ContinuousLinearMap.ext fun A ↦ ?_
      have h₁ (Φ : Quad S N) (A : Forms) : K' i Φ (piF1 hG Ω A) = K' i Φ A := congrArg (fun T : Forms →L[ℂ] Forms ↦ T A) (hΩ i Φ Ω hi)
      change realTerm (formConj hG S β) (formConj hG S β) K' i Φ (piF1 hG Ω A) = realTerm (formConj hG S β) (formConj hG S β) K' i Φ A
      rw [realTerm_apply, realTerm_apply, ← piF1_formConj, h₁, h₁]

end CoreLean.WalkFamilies

end
