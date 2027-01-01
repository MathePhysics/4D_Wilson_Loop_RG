module

public import CoreLean.WilsonLoop.Core.RealFieldFamilies
public import CoreLean.WilsonLoop.Core.WalkOperatorsReal

/-!
# The real versions of the three families expand the same operators at a real quadruple

Core, `prop:parameter-field`(i) with `lem:real-walk-families`(ii): at a quadruple `Φ = Φ^*` at which the operators `H`, `H₀`, and `G̃` are real, the real versions of their families of walks sum to the same operators, on all data and on all sources in divergence form.

* `WalkFamilies.realTerm_isWalkExpansion`: the criterion, for an operator with `(𝒦 μ^*)^* = 𝒦 μ`.
* `WalkFamilies.AreOperatorsReal.expansion_H`, `.expansion_H0`, `.expansion_T`: **the three expansions**.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete SFBounds WalkBridge WalkLocal PartitionUnity ConjAlgebra CompressedInverse

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

section General

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂}

/-- An operator which maps the real objects to real ones, and which reads an object through a projection onto the objects with values in `𝔤^c` which commutes with the adjoint, satisfies `(𝒦 μ^*)^* = 𝒦 μ` for all `μ`. -/
theorem star_apply_star_of_real (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) (L : E₁ →L[ℂ] E₂) (p : E₁ → E₁) (hp : ∀ f, L (p f) = L f) (hpl : ∀ f, p f ∈ c₁.lieC) (hps : ∀ f, p (c₁.star f) = c₁.star (p f))
    (hreal : ∀ f ∈ c₁.lieC, c₁.star f = f → L f ∈ c₂.lieC ∧ c₂.star (L f) = L f) (f : E₁) : c₂.star (L (c₁.star f)) = L f := by
  rw [← hp (c₁.star f), hps, conj_eq_of_real c₁ c₂ L hreal (p f) (hpl f), hp]

/-- **The real version of a family expands the same operator at a real quadruple** (Core, `lem:real-walk-families`(ii)), for an operator with `(𝒦 μ^*)^* = 𝒦 μ`. -/
theorem realTerm_isWalkExpansion (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr) {Φ : Quad S N} (hΦ : Φ.conj = Φ) {L : E₁ →L[ℂ] E₂} (hexp : IsWalkExpansion K Φ L) (hL : ∀ f, c₂.star (L (c₁.star f)) = L f) :
    IsWalkExpansion (realTerm c₁ c₂ K) Φ L := fun f ↦ by
  have h₂ := c₂.starL.hasSum (hexp (c₁.star f))
  have h₃ := ((hexp f).add h₂).const_smul (1 / 2 : ℂ)
  simp only [ObjKind.ConjStr.starL_apply, hL] at h₃
  have e : (1 / 2 : ℂ) • (L f + L f) = L f := by module
  rw [e] at h₃
  refine h₃.congr_fun fun ι ↦ ?_
  rw [realTerm_apply, hΦ]

end General

/-- The real forms are those with values in `𝔤`. -/
theorem formConj_real_iff (hG : G.LieInput) (β : ℝ) (A : Forms) : (A ∈ (formConj hG S β).lieC ∧ (formConj hG S β).star A = A) ↔ ∀ i x, A i x ∈ G.lie :=
  ⟨fun h i x ↦ GaugeGroup.mem_lie_iff.2 ⟨h.1 i x, congrFun (congrFun h.2 i) x⟩,
    fun h ↦ ⟨fun i x ↦ GaugeGroup.lie_subset_lieC (h i x), funext fun i ↦ funext fun x ↦ (h i x).1⟩⟩

/-- The real data are those with values in `𝔤`. -/
theorem dataConj_real (hG : G.LieInput) {ν : LBond S → Mat} (h : ν ∈ (dataConj hG S).lieC) (h' : (dataConj hG S).star ν = ν) (c : LBond S) : ν c ∈ G.lie :=
  GaugeGroup.mem_lie_iff.2 ⟨h c, congrFun h' c⟩

/-- The projection of the data onto `𝔤^c` commutes with the adjoint. -/
theorem projD_dataConj [NeZero N] (hG : G.LieInput) (ν : LBond S → Mat) : projD hG S ((dataConj hG S).star ν) = (dataConj hG S).star (projD hG S ν) :=
  funext fun c ↦ piProj_conjTranspose hG (ν c)

/-- The source form of a real quadruple: the configuration is its own conjugate, and the current is hermitian. -/
theorem Quad.J_hermitian_of_conj_eq {Φ : Quad S N} (hΦ : Φ.conj = Φ) (i : Fin 4) (x : Fine) : (Φ.J i x)ᴴ = Φ.J i x :=
  (Quad.J_conj Φ i x).symm.trans (congrArg (fun Ψ : Quad S N ↦ Ψ.J i x) hΦ)

/-- The quadruple of a gauge field and a current with values in `𝔤` is real. -/
theorem Quad.conj_ofPair {U : Config N (SequenceAverages.N0 S)} {J : Forms} (hU : ∀ μ x, U μ x ∈ G.carrier) (hJ : ∀ μ x, J μ x ∈ G.lie) : (Quad.ofPair U J).conj = Quad.ofPair U J := by
  have h₁ : conjCfg U = U := funext fun μ ↦ funext fun x ↦ conjU_of_unitary (G.unitary _ (hU μ x))
  have h₂ : (fun μ x ↦ (J μ x)ᴴ) = J := funext fun μ ↦ funext fun x ↦ (hJ μ x).1
  simp only [Quad.conj, Quad.ofPair, h₁, h₂, Pi.zero_apply, Matrix.conjTranspose_zero]
  rfl

namespace AreOperatorsReal

variable [NeZero N] {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))} {Φ : Quad S N} {β : ℝ}

/-- A linear map from the data to the forms which is real on the data with values in `𝔤` and reads the projection of the data onto `𝔤^c` commutes with the adjoint. -/
theorem star_of_data (T : (LBond S → Mat) →L[ℂ] Forms) (hT : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → ∀ i x, T ν i x ∈ G.lie) (hp : ∀ ν, T (projD hG S ν) = T ν) (ν : LBond S → Mat) :
    (formConj hG S β).star (T ((dataConj hG S).star ν)) = T ν :=
  star_apply_star_of_real (dataConj hG S) (formConj hG S β) T (projD hG S) hp (fun ν c ↦ proj_mem hG (ν c)) (projD_dataConj hG)
    (fun ν h h' ↦ (formConj_real_iff hG β (T ν)).2 (hT ν (dataConj_real hG h h'))) ν

/-- **The real version of the family of `H` expands `H`.** -/
theorem expansion_H (h : AreOperatorsReal hG ΩD Φ.U Φ.J) (hΦ : Φ.conj = Φ) {I : Type*} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] Forms}
    (hexp : IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (hpiD hG (S.ef ⁻¹' ΩD) Φ))) (hid : hpiD hG (S.ef ⁻¹' ΩD) Φ = dirichletHpi hG ΩD Φ.U Φ.J) :
    IsWalkExpansion (realTerm (dataConj hG S) (formConj hG S β) K) Φ (LinearMap.toContinuousLinearMap (hpiD hG (S.ef ⁻¹' ΩD) Φ)) := by
  refine realTerm_isWalkExpansion _ _ hΦ hexp fun ν ↦ ?_
  rw [hid]
  exact star_of_data (LinearMap.toContinuousLinearMap (dirichletHpi hG ΩD Φ.U Φ.J)) h.Hpi
    (fun ν ↦ congrArg (fun μ : LBond S → Mat ↦ dirichletGpi S hG (retainedFunctionalData ΩD Φ.U Φ.J) (QseqStar S (fun _ ↦ True) logM Φ.U μ))
      (retainedLayerInverseL_projD hG ΩD Φ.U (dirichletGpi S hG (retainedFunctionalData ΩD Φ.U Φ.J)) ν)) ν

/-- **The real version of the family of `H₀` expands `H₀`**, in the form `G Q^* ∘ Inv` of `prop:parameter-field`(i), with the real part of `Inv`. -/
theorem expansion_H0 (h : AreOperatorsReal hG ΩD Φ.U Φ.J) (hΦ : Φ.conj = Φ) {I : Type*} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] Forms} {Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hexp : IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S))).comp ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ ↦ True) logM Φ.U)).comp Inv)))
    (hid : ∀ ν, dirichletH0 hG ΩD Φ.U ν = GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM Φ.U (Inv (projD hG S ν)))) :
    ∃ Inv' : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
      IsWalkExpansion (realTerm (dataConj hG S) (formConj hG S β) K) Φ ((LinearMap.toContinuousLinearMap (GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S))).comp ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ ↦ True) logM Φ.U)).comp Inv')) ∧
      ∀ ν, dirichletH0 hG ΩD Φ.U ν = GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM Φ.U (Inv' (projD hG S ν))) := by
  obtain ⟨T, hT⟩ : ∃ T : (LBond S → Mat) →ₗ[ℂ] Forms, T = GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S) ∘ₗ QseqStar S (fun _ ↦ True) logM Φ.U := ⟨_, rfl⟩
  have hTa (μ : LBond S → Mat) : GsD S hG (fun _ ↦ True) logM Φ.U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (QseqStar S (fun _ ↦ True) logM Φ.U μ) = T μ := by rw [hT]; rfl
  -- the two maps commute with the adjoint
  have hTs (μ : LBond S → Mat) : (formConj hG S β).star (T μ) = T ((dataConj hG S).star μ) := by
    have h₁ := star_of_data (hG := hG) (β := β) (LinearMap.toContinuousLinearMap T) (fun ν hν i x ↦ by rw [LinearMap.coe_toContinuousLinearMap', ← hTa]; exact h.lift ν hν i x)
      (fun ν ↦ by rw [LinearMap.coe_toContinuousLinearMap', ← hTa, ← hTa]; exact h.lift_projD ν) ((dataConj hG S).star μ)
    rwa [(dataConj hG S).star_star] at h₁
  have hH (ν : LBond S → Mat) : (formConj hG S β).star (dirichletH0 hG ΩD Φ.U ((dataConj hG S).star ν)) = dirichletH0 hG ΩD Φ.U ν :=
    star_of_data (LinearMap.toContinuousLinearMap (dirichletH0 hG ΩD Φ.U)) h.H0
      (fun ν ↦ by
        change dirichletH0 hG ΩD Φ.U (projD hG S ν) = dirichletH0 hG ΩD Φ.U ν
        rw [hid, hid, projD_idem]) ν
  have hi (μ : LBond S → Mat) : ((1 / 2 : ℂ) • (Inv + conjOp (dataConj hG S) (dataConj hG S) Inv)) μ = (1 / 2 : ℂ) • (Inv μ + (dataConj hG S).star (Inv ((dataConj hG S).star μ))) := rfl
  refine ⟨(1 / 2 : ℂ) • (Inv + conjOp (dataConj hG S) (dataConj hG S) Inv), fun μ ↦ ?_, fun ν ↦ ?_⟩
  · have h₁ : HasSum (fun ι ↦ K ι Φ μ) (T (Inv μ)) := (hTa (Inv μ)) ▸ hexp μ
    have h₂ : HasSum (fun ι ↦ K ι Φ ((dataConj hG S).star μ)) (T (Inv ((dataConj hG S).star μ))) := (hTa (Inv ((dataConj hG S).star μ))) ▸ hexp ((dataConj hG S).star μ)
    have h₃ := (h₁.add ((formConj hG S β).starL.hasSum h₂)).const_smul (1 / 2 : ℂ)
    simp only [ObjKind.ConjStr.starL_apply, hTs] at h₃
    have h₄ : (1 / 2 : ℂ) • (T (Inv μ) + T ((dataConj hG S).star (Inv ((dataConj hG S).star μ)))) = T (((1 / 2 : ℂ) • (Inv + conjOp (dataConj hG S) (dataConj hG S) Inv)) μ) := by
      rw [hi, map_smul, map_add]
    rw [h₄, ← hTa] at h₃
    refine h₃.congr_fun fun ι ↦ ?_
    rw [realTerm_apply, hΦ]
  · rw [hTa, hi, map_smul, map_add, ← hTs, ← projD_dataConj, ← hTa, ← hTa, ← hid, ← hid, hH]
    module

/-- **The real version of the family of `G̃` expands `G̃`** on the sources in divergence form. -/
theorem expansion_T (h : AreOperatorsReal hG ΩD Φ.U Φ.J) (hΦ : Φ.conj = Φ) {I : Type*} {K : I → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Forms}
    (hexp : IsWalkExpansion K Φ ((LinearMap.toContinuousLinearMap (gtD hG (S.ef ⁻¹' ΩD) Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))) (hid : gtD hG (S.ef ⁻¹' ΩD) Φ = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J) :
    IsWalkExpansion (realTerm (sourceConj hG S β) (formConj hG S β) K) Φ ((LinearMap.toContinuousLinearMap (gtD hG (S.ef ⁻¹' ΩD) Φ)).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) := by
  have hFP (A : Forms) : dirichletGc hG ΩD Φ.U Φ.J (piF1 hG (S.ef ⁻¹' ΩD) A) = dirichletGc hG ΩD Φ.U Φ.J A := cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD)) A
  have hG' (A : Forms) : (formConj hG S β).star (retainedSecondProjectedGreen hG ΩD Φ.U Φ.J ((formConj hG S β).star A)) = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J A :=
    star_apply_star_of_real (formConj hG S β) (formConj hG S β) (LinearMap.toContinuousLinearMap (retainedSecondProjectedGreen hG ΩD Φ.U Φ.J)) (piF1 hG (S.ef ⁻¹' ΩD))
      (fun A ↦ by
        change retainedSecondProjectedGreen hG ΩD Φ.U Φ.J (piF1 hG (S.ef ⁻¹' ΩD) A) = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J A
        simp only [retainedSecondProjectedGreen, LinearMap.sub_apply, LinearMap.comp_apply, hFP])
      (fun A ↦ QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) A) (piF1_formConj hG β (S.ef ⁻¹' ΩD))
      (fun A h₁ h₂ ↦ (formConj_real_iff hG β (retainedSecondProjectedGreen hG ΩD Φ.U Φ.J A)).2 (h.second A ((formConj_real_iff hG β A).1 ⟨h₁, h₂⟩))) A
  have hU : conjCfg Φ.U = Φ.U := congrArg Quad.U hΦ
  refine realTerm_isWalkExpansion _ _ hΦ hexp fun s ↦ ?_
  have hs : fSource Φ.U ((sourceConj hG S β).star s) = (formConj hG S β).star (fSource Φ.U s) := by
    have h₁ := fSource_sourceConj hG β Φ.U s
    rwa [hU] at h₁
  change (formConj hG S β).star (gtD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U ((sourceConj hG S β).star s))) = gtD hG (S.ef ⁻¹' ΩD) Φ (fSource Φ.U s)
  rw [hs, hid]
  exact hG' (fSource Φ.U s)

end AreOperatorsReal

end CoreLean.WalkFamilies

end
