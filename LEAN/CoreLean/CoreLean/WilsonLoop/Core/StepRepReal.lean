module

public import CoreLean.WilsonLoop.Core.CreatedFunction
public import CoreLean.WilsonLoop.Core.SpaceNumbers
public import CoreLean.WilsonLoop.Core.JoinedPairs

@[expose] public section

/-!
# Representatives of real pairs

The second entry of a pair of the space has the form `𝐉 = D^*_UK + D_Uψ + p` (Core, `def:local-divergence-form`). If the pair is real, the Hermitian parts of
the forms `K`, `ψ`, `p` have the same properties, because the derivatives with a gauge field `U` commute with the Hermitian part. So a real pair has a
representative whose forms are real, and the terms of the old densities are invariant along the moved pairs over it.

* `matLine_Ds2`, `matLine_D0`: the derivatives commute with the Hermitian part.
* `StepRep.hermitian`: the representative with the Hermitian parts of the forms.
* `StepRep.innerPair`: the representative of the pair with the second entry `0` at the bonds which are not interior.
* `pairForms_isReal`: the forms of a real pair are real.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (matLine matLine_add norm_matLine_zero_le matLine_D0 matLine_Ds2 matLine_sub matLine_Ad matLine_realSmul matLine_zero matLine_real matLine_neg pairForms BaseForms)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The Hermitian part -/

section Derivatives

variable {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}

/-- **The Hermitian parts of the forms** of a real second entry. -/
theorem divergenceForms_hermitian {hG : G.LieInput} {β γ : ℝ} {W : Set (Tor (ellT S.L S.mT))} {j : ℕ} {J : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (h : DivergenceFormsOn S hG β W U j γ J K ψ p)
    (hJ : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S W) μ x → J μ x ∈ G.lie) :
    DivergenceFormsOn S hG β W U j γ J (fun μ ν y => matLine (K μ ν y) 0) (fun y => matLine (ψ y) 0) (fun μ y => matLine (p μ y) 0) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), U.hol γ ∈ G.carrier := fun γ => hol_mem_G G fun t _ => val_mem_G G hU t
  have hm : ∀ {M : Mat}, M ∈ G.lieC → matLine M 0 ∈ G.lieC := fun hM => WilsonLoop.matLine_mem hG hM 0
  have hgo : ∀ {i : ℕ} {a b : ℝ}, a ≤ b → sp S.L S.k j ^ i * b ≤ γ → sp S.L S.k j ^ i * a ≤ γ := fun hab hb =>
    (mul_le_mul_of_nonneg_left hab (pow_pos hs _).le).trans hb
  refine ⟨fun μ ν x hne hx => hm (h.K_mem μ ν x hne hx), fun x hx => hm (h.ψ_mem x hx), fun μ x hx => hm (h.p_mem μ x hx), fun μ x hx => ?_,
    hgo ?_ h.K_sup, hgo ?_ h.K_holder, hgo ?_ h.ψ_sup, hgo ?_ h.ψ_holder, hgo ?_ h.p_sup, fun μ ν x hne hx => ?_⟩
  · rw [matLine_Ds2 hU, matLine_D0 hU, ← matLine_add, ← matLine_add, ← h.eq μ x hx, matLine_zero (hJ μ x hx)]
  · exact (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => (norm_matLine_zero_le _).trans
      (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => q.1 ≠ q.2.1 ∧
        PlaqIn (RetainedSmallField.fineSet S W) q.1 q.2.1 q.2.2) (f := fun q => ‖K q.1 q.2.1 q.2.2‖) hq)
  · refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun q x x' Γ hb hx hd hs' => ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ((holderNormOn_le_iff (L := S.L) (j := j) (U := U) (β := β)
      (f := fun q : Fin 4 × Fin 4 => K q.1 q.2) (P := fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ W)
        holderNormOn_nonneg).1 le_rfl q x x' Γ hb hx hd hs')
    rw [← matLine_Ad (hhol Γ), ← matLine_sub]
    exact norm_matLine_zero_le _
  · exact (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun x hx => (norm_matLine_zero_le _).trans
      (le_supOn (P := fun x : Site (SequenceAverages.N0 S) => x ∈ RetainedSmallField.fineSet S W) (f := fun x => ‖ψ x‖) hx)
  · refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun q x x' Γ hb hx hd hs' => ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ((holderNormOn_le_iff (L := S.L) (j := j) (U := U) (β := β)
      (f := fun _ : Unit => ψ) (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ W) holderNormOn_nonneg).1 le_rfl q x x' Γ hb hx hd hs')
    rw [← matLine_Ad (hhol Γ), ← matLine_sub]
    exact norm_matLine_zero_le _
  · exact (supOn_le_iff (supOn_nonneg fun _ => norm_nonneg _)).2 fun q hq => (norm_matLine_zero_le _).trans
      (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => IsInteriorBond S (RetainedSmallField.fineSet S W) q.1 q.2)
        (f := fun q => ‖p q.1 q.2‖) hq)
  · show matLine (K ν μ x) 0 = -matLine (K μ ν x) 0
    rw [h.K_skew μ ν x hne hx, matLine_neg]

end Derivatives

/-! ### The forms of a real pair -/

section Forms

variable {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))} {A' : XBonds S W → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}

/-- The forms of a pair are real if they are real on the set. -/
theorem pairForms_isReal (hG : G.LieInput) (hA : ∀ b, A' b ∈ G.lie) (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S W) μ ν x → K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ RetainedSmallField.fineSet S W, ψ x ∈ G.lie)
    (hp : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S W) μ x → p μ x ∈ G.lie) : (pairForms S W A' K ψ p).IsReal G := by
  have h0 : (0 : Mat) ∈ G.lie := GaugeGroup.zero_mem_lie G
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
  · show formValue S W A' μ x ∈ G.lie
    unfold formValue
    split_ifs
    · exact hA _
    · exact h0
  · show (if μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S W) μ ν x then K μ ν x else 0) ∈ G.lie
    split_ifs with h
    · exact hK μ ν x h.1 h.2
    · exact h0
  · show (if x ∈ RetainedSmallField.fineSet S W then ψ x else 0) ∈ G.lie
    split_ifs with h
    · exact hψ x h
    · exact h0
  · show (if IsInteriorBond S (RetainedSmallField.fineSet S W) μ x then p μ x else 0) ∈ G.lie
    split_ifs with h
    · exact hp μ x h
    · exact h0

end Forms

/-! ### Representatives -/

namespace StepGeometry

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Z : Set 𝒢.Tr} {Br : ℝ} {hBr : 1 ≤ Br}
  {a₀ a₁ : ℝ} {q : PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N}
  {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
  {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}

/-- A representative of a pair represents the pair with the second entry `0` at the bonds which are not interior. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.StepRep.innerPair (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p) : 𝒢.StepRep Br hBr Z a₀ a₁ (WalkFamilies.innerPair q) U A' K ψ p := by
  have hD : DivergenceFormsOn 𝒢.S hG 𝒢.Q.βd Z (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) (n + 1) a₀
      (formValue 𝒢.S Z (WalkFamilies.innerPair q).2) K ψ p :=
    { h.div with
      eq := fun μ x hx => by
        have e : formValue 𝒢.S Z (WalkFamilies.innerPair q).2 μ x = formValue 𝒢.S Z q.2 μ x := by
          have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := hx.1
          rw [formValue_on 𝒢.S (WalkFamilies.innerPair q).2 hb, formValue_on 𝒢.S q.2 hb]
          exact ite_eq_left (show InnerBond ⟨(μ, x), hb⟩ from hx)
        rw [e]; exact h.div.eq μ x hx }
  have hm : ∀ b, (WalkFamilies.innerPair q).2 b ∈ G.lieC := fun b => by
    show (if InnerBond b then q.2 b else 0) ∈ G.lieC
    split_ifs
    · exact h.rep.second_mem b
    · exact (G.lieCSubmodule hG).zero_mem
  exact ⟨⟨hm, h.rep.rep, h.rep.real_mem, h.rep.real_plaq, h.rep.real_boxes, h.rep.form_mem, h.rep.form_sup, h.rep.form_grad, h.rep.plaq_bound,
    ⟨h.rep.second_size.1, K, ψ, p, hD⟩, h.rep.derived⟩, h.boxes, hD, h.skew⟩

/-- **A real pair is represented with the Hermitian parts of its forms.** -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.StepRep.hermitian (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p)
    (hq : ∀ b, InnerBond b → q.2 b ∈ G.lie) :
    𝒢.StepRep Br hBr Z a₀ a₁ q U A' (fun μ ν y => matLine (K μ ν y) 0) (fun y => matLine (ψ y) 0) (fun μ y => matLine (p μ y) 0) := by
  have hU := supportedConfigValue_isGField 𝒢.S G _ U h.rep.real_mem
  refine ⟨h.rep, h.boxes, divergenceForms_hermitian hU h.div fun μ x hx => ?_, fun μ ν x => ?_⟩
  · have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := hx.1
    rw [formValue_on 𝒢.S q.2 hb]; exact hq ⟨(μ, x), hb⟩ hx
  · show matLine (K ν μ x) 0 = -matLine (K μ ν x) 0
    rw [h.skew μ ν x, matLine_neg]

/-- The form `A'` of a representative is at most `α'₁` in the lattice unit. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.StepRep.norm_form_le (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p) (b) : ‖PairConcrete.aC 𝒢.S • A' b‖ ≤ a₁ := by
  have hsp := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos (n + 1)
  have h2 : sp 𝒢.S.L 𝒢.S.k (n + 1) * ‖A' b‖ ≤ a₁ := by
    refine (mul_le_mul_of_nonneg_left ?_ hsp.le).trans h.rep.form_sup
    have h1 := le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 𝒢.S) => q.2 ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S Z) q.1)
      (f := fun q => ‖formValue 𝒢.S Z A' q.1 q.2‖) (a := b.val) b.2
    rwa [formValue_on 𝒢.S A' b.2] at h1
  have h3 : SequenceAverages.a0 𝒢.S ≤ sp 𝒢.S.L 𝒢.S.k (n + 1) := by
    have h4 := Lattices.SeqDom.sp_mono 𝒢.S (Nat.zero_le (n + 1))
    rwa [show sp 𝒢.S.L 𝒢.S.k 0 = SequenceAverages.a0 𝒢.S by unfold sp SequenceAverages.a0; rw [pow_zero, one_mul]] at h4
  rw [norm_smul, show ‖PairConcrete.aC 𝒢.S‖ = SequenceAverages.a0 𝒢.S from
    (Complex.norm_real _).trans (Real.norm_of_nonneg (SequenceAverages.a0_pos 𝒢.S).le)]
  exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h2

/-- The form `A'` of a real pair is real if it is small. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.StepRep.form_real (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p) (hq : 𝒢.PairReal q) {r : ℝ}
    (hr : ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M‖ ≤ r → expU (Complex.I • M) ∈ G.carrier → M ∈ G.lie) (hA : ∀ b, ‖PairConcrete.aC 𝒢.S • A' b‖ ≤ r) (b) :
    A' b ∈ G.lie := by
  have ha0 : (SequenceAverages.a0 𝒢.S) ≠ 0 := (SequenceAverages.a0_pos 𝒢.S).ne'
  have h1 : expU (Complex.I • (PairConcrete.aC 𝒢.S • A' b)) ∈ G.carrier := by
    have h2 := G.carrier.mul_mem (hq.1 b) (G.carrier.inv_mem (h.rep.real_mem b))
    rwa [h.rep.rep b, mul_inv_cancel_right, mul_smul] at h2
  have h3 := G.smul_mem_lie (hr _ (hA b) h1) (SequenceAverages.a0 𝒢.S)⁻¹
  have e : (((SequenceAverages.a0 𝒢.S)⁻¹ : ℝ) : ℂ) • (PairConcrete.aC 𝒢.S • A' b) = A' b := by
    show (((SequenceAverages.a0 𝒢.S)⁻¹ : ℝ) : ℂ) • ((SequenceAverages.a0 𝒢.S : ℂ) • A' b) = A' b
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha0, Complex.ofReal_one, one_smul]
  rwa [e] at h3

/-- **The forms of a real pair are real**, if `K` and `ψ` are and the form `A'` is small. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.StepRep.isReal (h : 𝒢.StepRep Br hBr Z a₀ a₁ q U A' K ψ p) (hq : 𝒢.PairReal q) {r : ℝ}
    (hr : ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M‖ ≤ r → expU (Complex.I • M) ∈ G.carrier → M ∈ G.lie) (hA : ∀ b, ‖PairConcrete.aC 𝒢.S • A' b‖ ≤ r)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet 𝒢.S Z) μ ν x → K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S Z, ψ x ∈ G.lie) : (pairForms 𝒢.S Z A' K ψ p).IsReal G := by
  have hU := supportedConfigValue_isGField 𝒢.S G _ U h.rep.real_mem
  refine pairForms_isReal hG (h.form_real hq hr hA) hK hψ fun μ x hx => ?_
  · -- `p = 𝐉 - D^*_UK - D_Uψ`, and the Hermitian part of the right side is the right side
    have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := hx.1
    have hJ : formValue 𝒢.S Z q.2 μ x ∈ G.lie := by rw [formValue_on 𝒢.S q.2 hb]; exact hq.2 _
    have h2 := (divergenceForms_hermitian hU h.div fun μ x hx => by
      have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) := hx.1
      rw [formValue_on 𝒢.S q.2 hb]; exact hq.2 _).eq μ x hx
    have h1 := h.div.eq μ x hx
    have eK : Ds2 (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) (fun μ ν y => matLine (K μ ν y) 0) μ x =
        Ds2 (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) K μ x := by
      unfold Ds2
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs with hνμ
      · obtain ⟨p1, p2⟩ := hx.2 ν hνμ
        show (PairConcrete.aC 𝒢.S)⁻¹ • (Ad _ (matLine (K ν μ (x - unit _ ν)) 0) - matLine (K ν μ x) 0) =
          (PairConcrete.aC 𝒢.S)⁻¹ • (Ad _ (K ν μ (x - unit _ ν)) - K ν μ x)
        rw [matLine_zero (hK ν μ x hνμ (RetainedSmallField.plaqIn_swap p1)), matLine_zero (hK ν μ _ hνμ (RetainedSmallField.plaqIn_swap p2))]
      · rfl
    have eψ : D0 (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) (fun y => matLine (ψ y) 0) μ x =
        D0 (PairConcrete.aC 𝒢.S) (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) U) ψ μ x := by
      show (PairConcrete.aC 𝒢.S)⁻¹ • (Ad _ (matLine (ψ (x + unit _ μ)) 0) - matLine (ψ x) 0) = (PairConcrete.aC 𝒢.S)⁻¹ • (Ad _ (ψ (x + unit _ μ)) - ψ x)
      rw [matLine_zero (hψ _ hx.1.1), matLine_zero (hψ _ hx.1.2)]
    rw [eK, eψ] at h2
    have e : p μ x = matLine (p μ x) 0 := add_left_cancel (h1.symm.trans h2)
    rw [e]
    exact_mod_cast matLine_real hG (h.div.p_mem μ x hx) 0

end StepGeometry

end WalkFamilies
end CoreLean

end
