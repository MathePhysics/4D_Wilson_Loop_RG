module

public import CoreLean.WilsonLoop.Core.CollectedClass
public import CoreLean.WilsonLoop.Core.DerivedConj

@[expose] public section

/-!
# The Open Classes and the Conjugation

The terms of the second family are the real parts `½(𝐄(q) + conj 𝐄(q̄))` of terms of the construction, with the conjugate pair `q̄ = ((𝐔^*)⁻¹, 𝐉^*)`. So their classes have
to be closed under the conjugation. The conjugate of a moved pair is the moved pair over the conjugate, for the adjoint fields, and these have the same bounds.

* `conjPair_movedPair`, `isMoveField_conj`: the moves and the conjugation.
* `ConjClosed`: a class is closed under the conjugation; `ConjClosed.moveArgs`, `conjClosed_pairClass`, `conjClosed_orbitPairs`, `conjClosed_collectedPairs`.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies ConjAlgebra

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit [NeZero N] in
theorem pairConfig_conjPair {X : Set Torus} (q : RetainedSmallField.PairOn (N := N) S X) : pairConfig S (conjPair q) = conjC (pairConfig S q) :=
  funext fun μ => funext fun x => by
    by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
    · exact (configValue_on S _ h).trans (congrArg conjU (configValue_on S _ h)).symm
    · show supportedConfigValue S _ _ μ x = conjU (supportedConfigValue S _ _ μ x)
      unfold supportedConfigValue
      rw [dite_eq_right h, dite_eq_right h]
      exact (conjU_of_unitary (one_mem _)).symm

/-- **The conjugate of a moved pair is the moved pair over the conjugate**, for the adjoint fields. -/
theorem conjPair_movedPair (hG : G.LieInput) {X : Set Torus} (q : RetainedSmallField.PairOn (N := N) S X) (A : Form1 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) : conjPair (movedPair S hG q A ψ) = movedPair S hG (conjPair q) (fun μ x => (A μ x)ᴴ) fun x => (ψ x)ᴴ := by
  have hE : expMul (aC S) (fun μ x => (A μ x)ᴴ) (conjC (pairConfig S q)) = conjC (expMul (aC S) A (pairConfig S q)) := funext fun μ => funext fun x => by
    show expU ((Complex.I * aC S) • (A μ x)ᴴ) * conjU (pairConfig S q μ x) = conjU (expU ((Complex.I * aC S) • A μ x) * pairConfig S q μ x)
    rw [conjU_mul, mul_smul, mul_smul, conjU_expU, Matrix.conjTranspose_smul, star_aC]
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · have h1 := congrFun (congrFun hE b.1.1) b.1.2
    rw [← pairConfig_conjPair] at h1
    refine Eq.trans ?_ (Eq.trans h1.symm ?_)
    · show conjU (expU (Complex.I • (((a0 S : ℝ) : ℂ) • A b.1.1 b.1.2)) * pairConfig S q b.1.1 b.1.2) = conjU (expU ((Complex.I * aC S) • A b.1.1 b.1.2) * pairConfig S q b.1.1 b.1.2)
      rw [mul_smul]
    · show expU ((Complex.I * aC S) • (A b.1.1 b.1.2)ᴴ) * _ = expU (Complex.I • (((a0 S : ℝ) : ℂ) • (A b.1.1 b.1.2)ᴴ)) * _
      rw [mul_smul]
  · show (movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ b.1.1 b.1.2)ᴴ =
      movedSecond S hG (pairConfig S (conjPair q)) (formValue S X (conjPair q).2) (fun μ x => (A μ x)ᴴ) (fun x => (ψ x)ᴴ) b.1.1 b.1.2
    have e2 : D0 (aC S) (conjC (pairConfig S q)) (fun x => (ψ x)ᴴ) b.1.1 b.1.2 = (D0 (aC S) (pairConfig S q) ψ b.1.1 b.1.2)ᴴ := Dfw_conjC star_aC _ _ _ _
    rw [movedSecond_eq, movedSecond_eq, pairConfig_conjPair, hE, current_conjC star_aC, current_conjC star_aC, e2, formValue_on S _ b.2, formValue_on S _ b.2,
      Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
    rfl

/-- **The adjoint fields of a move are the fields of a move.** -/
theorem isMoveField_conj {hG : G.LieInput} {Q : PairSetting hG S} {m : ℕ} {X : Set Torus} {U : Config N (SequenceAverages.N0 S)} (hU : conjC U = U) {h : ℝ}
    {A : Form1 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q m X U h A ψ) :
    IsMoveField Q m X U h (fun μ x => (A μ x)ᴴ) fun x => (ψ x)ᴴ := by
  have hsup : ∀ {ι : Type} (P : ι → Prop) (f : ι → Mat), RetainedSmallField.supOn P (fun q => ‖(f q)ᴴ‖) = RetainedSmallField.supOn P (fun q => ‖f q‖) := fun P f =>
    congrArg sSup (Set.image_congr fun q _ => Matrix.l2_opNorm_conjTranspose _)
  have hg : Transports.gradU (aC S) U (fun μ x => (A μ x)ᴴ) = fun q x => (Transports.gradU (aC S) U A q x)ᴴ := funext fun q => funext fun x => by
    have e := Dfw_conjC (star_aC (S := S)) U q.1 (A q.2) x
    rw [hU] at e
    exact e
  exact {
    form_mem := fun μ x => GaugeGroup.conjTranspose_mem_lieC (hA.form_mem μ x)
    fun_mem := fun x => GaugeGroup.conjTranspose_mem_lieC (hA.fun_mem x)
    form := {
      sup := (congrArg (sp S.L S.k m * ·) (hsup _ fun q : Fin 4 × Fine => A q.1 q.2)).trans_le hA.form.sup
      grad := by
        unfold supGradOn
        rw [hg]
        exact (congrArg (sp S.L S.k m ^ 2 * ·) (hsup _ fun q : Fin 4 × Fin 4 × Fine => Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2)).trans_le hA.form.grad
      holder := by
        unfold holderGradOn
        rw [hg]
        exact (congrArg (sp S.L S.k m ^ 2 * ·) (holderNormOn_conj S.L m hU Q.βd (Transports.gradU (aC S) U A) _)).trans_le hA.form.holder }
    fun_sup := (congrArg (sp S.L S.k m ^ 2 * ·) (hsup _ ψ)).trans_le hA.fun_sup
    fun_holder := (congrArg (sp S.L S.k m ^ 2 * ·) (holderNormOn_conj S.L m hU Q.βd (fun _ : Unit => ψ) _)).trans_le hA.fun_holder }

/-! ### The classes -/

/-- **A class is closed under the conjugation**, over the gauge fields with values in `G`. -/
def ConjClosed (G : GaugeGroup N) (𝒪 : RealPairSets S N) : Prop := ∀ X q U, (∀ b, U b ∈ G.carrier) → (q, U) ∈ 𝒪 X → (conjPair q, U) ∈ 𝒪 X

omit [NeZero N] in
theorem conjC_supportedConfigValue {W : Set Fine} {U : SupportedConfig S W N} (hU : ∀ b, U b ∈ G.carrier) :
    conjC (supportedConfigValue S W U) = supportedConfigValue S W U := conjC_of_isGField (G := G) fun μ x => by
  unfold supportedConfigValue
  split_ifs
  · exact hU _
  · exact G.carrier.one_mem

theorem ConjClosed.moveArgs {hG : G.LieInput} {Q : PairSetting hG S} {m : ℕ} {h : ℝ} {𝒪 : RealPairSets S N} (h𝒪 : ConjClosed G 𝒪) :
    ConjClosed G (WilsonLoop.moveArgs Q m h 𝒪) := fun X q U hU hq A ψ hA => by
  have h1 := h𝒪 X _ U hU (hq _ _ (isMoveField_conj (conjC_supportedConfigValue hU) hA))
  rw [conjPair_movedPair] at h1
  simpa only [Matrix.conjTranspose_conjTranspose] using h1

/-- **The classes of the recursion are closed under the conjugation**, if the sets `𝒟_m` are. -/
theorem conjClosed_pairClass {hG : G.LieInput} {Q : PairSetting hG S} {h : ℝ} {𝒟 : ℕ → RealPairSets S N} {n : ℕ} (h𝒟 : ∀ m ≤ n, ConjClosed G (𝒟 m)) :
    ∀ m ≤ n, ConjClosed G (pairClass Q h 𝒟 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm X q U hU hq
    obtain ⟨h1, h2⟩ := mem_pairClass.1 hq
    refine mem_pairClass.2 ⟨h𝒟 m hm X q U hU h1, fun j hj hj1 Y hY hd => ?_⟩
    have hb : ∀ b : XBonds S Y, (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S X) := fun b => ⟨hY b.2.1, hY b.2.2⟩
    have h3 := (ih j hj (hj.le.trans hm)).moveArgs (Q := Q) (h := h) Y _ _ (fun b => ?_) (h2 j hj hj1 Y hY hd)
    · refine Set.mem_of_eq_of_mem (congrArg (·, _) (Prod.ext (funext fun b => ?_) (funext fun b => ?_))) h3
      · exact (configValue_on S _ (hb b)).trans (congrArg conjU (configValue_on S _ (hb b))).symm
      · exact (formValue_on S _ (hb b)).trans (congrArg Matrix.conjTranspose (formValue_on S _ (hb b))).symm
    · rw [show restrictRealTo S X Y U b = U ⟨(b.1.1, b.1.2), hb b⟩ from configValue_on S _ (hb b)]
      exact hU _

variable {i : ℕ} {hi : i ≤ S.k} {R : RTermFamily N (stepGrid S hi)} {r : CubeGrid (SequenceAverages.N0 S)}

/-- The pairs at which the terms are defined with their transports are closed under the conjugation, if the domains of the terms are. -/
theorem conjClosed_orbitPairs (hR : ∀ X ∈ Cubes.domains (stepGrid S hi).num, ∀ q ∈ R.domain X, q.conj ∈ R.domain X) : ConjClosed G (orbitPairs (N := N) R r) := by
  intro X q U _ hq X' h1 h2 h h3 h4 Y hY e
  have hYd : Y ∈ Cubes.domains (stepGrid S hi).num := Cubes.mem_domains.2 (hY ▸ (h.cubeMap.isConn_image (Finset.subset_univ X')).2 h1)
  have h5 := hR Y hYd _ (hq X' h1 h2 h h3 h4 Y hY e)
  rw [PairOn.conj_transport] at h5
  have hb : ∀ b : bondsIn (R.sites X'), (b.1.1, b.1.2) ∈ supportBondSet S (fineSet S X) := fun b =>
    ⟨sites_subset_fineSet h2 (mem_bondsIn.1 b.2).1, sites_subset_fineSet h2 (mem_bondsIn.1 b.2).2⟩
  have e1 : pairRestrict (R.sites X') (pairConfig S (conjPair q), formValue S X (conjPair q).2) = (pairRestrict (R.sites X') (pairConfig S q, formValue S X q.2)).conj := by
    ext b : 2
    · exact (configValue_on S _ (hb b)).trans (congrArg conjU (configValue_on S _ (hb b))).symm
    · exact (formValue_on S _ (hb b)).trans (congrArg Matrix.conjTranspose (formValue_on S _ (hb b))).symm
  exact Set.mem_of_eq_of_mem (congrArg (fun p : PairOn N (R.sites X') => p.transport _ e) e1) h5

omit [NeZero N] in
theorem conjClosed_collectedPairs {R : ∀ i (hi : i ≤ S.k), RTermFamily N (stepGrid S hi)} {r : ∀ i, i ≤ S.k → CubeGrid (SequenceAverages.N0 S)} {I : ℕ → ℕ → Prop} {m : ℕ}
    (h : ∀ i (hi : i ≤ S.k), I m i → ConjClosed G (orbitPairs (R i hi) (r i hi))) : ConjClosed G (collectedPairs R r I m) :=
  fun X q U hU hq i hi hI => h i hi hI X q U hU (hq i hi hI)

end CoreLean.WilsonLoop

end
