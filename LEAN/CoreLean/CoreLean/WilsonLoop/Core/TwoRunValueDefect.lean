module

public import CoreLean.WilsonLoop.Core.TwoRunProductDefect
import CoreLean.WilsonLoop.Core.CurlLieValues
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.GradientValueProducts
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.TripleSetNorm
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunGradientDataA
import CoreLean.WilsonLoop.Core.TwoRunGradientForce
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticResponse
import CoreLean.WilsonLoop.Core.TwoRunTransposeTerms
import CoreLean.WilsonLoop.Lattice.Form1CutOff

/-!
# The small part of the value entry of two gradients

## Main statements

* `TwoRunStep.exists_norm_firstFormLiftT_apply_le_of_near` bounds the transpose lift at one
  bond using only the values of the fine form within five block spacings.
* `TwoRunStep.exists_value_defect` splits off the local products and bounds the remaining
  one-form as a source in `Y(σ)`.

## Implementation notes

We estimate the real Hessian remainder on interior bonds in each run. The comparison only
reads bonds beginning within `4a₀` of `Z^A(σ)`, so we extend the difference by zero elsewhere.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradient-triple`,
  `lem:form-lift`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  WalkFamilies PairConcrete ConcretePairing SequenceOperators LatticePaths RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

namespace ParameterFamilies

variable {S : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies S hG m n κ}
  {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
  {s : Tor (ellT S.L S.mT) → ℂ} {Φ : Quad S N} {X : Form1 N (SequenceAverages.N0 S)}

/-- After adding back the two transposes and removing the local products, only the real
Hessian remainder remains on interior bonds (Supplement `prop:two-run-gradients`). -/
private theorem IsSmallArgumentAt.norm_value_remainder_le {J C δ ε : ℝ}
    (h : E.IsSmallArgumentAt Yc σ s Φ X J (C * δ)) (hJ : 0 < J)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ha : a0 S ≤ J) (hε : a0 S / J ≤ ε)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hi : IsInteriorBond S (YSigma (S := S) m n Yc σ) μ x) :
    J ^ 3 * ‖(E.gradientValue Yc σ s Φ X +
      E.liftTranspose Yc σ s Φ (fderiv ℂ (fun A ↦ E.linearise Yc σ s Φ A -
        retainedTripleSetQuadratic _ Φ.U (retainedLieProjection hG A).val
          (retainedLieProjection hG A).val) X) Φ.J +
      E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) X)
        (E.firstTransposeArg Yc σ s Φ X) -
      (bondProduct (gradientCoeff (aC S) Φ.U (E.unshift Yc σ s Φ X))
          (curv (aC S) hG (E.movedConfig Yc σ s Φ X)) -
        bondProduct (hessCommCoeff Φ.U X) (curv (aC S) hG Φ.U))) μ x‖ ≤
      3 * √N ^ 3 * C ^ 3 * ε * δ := by
  classical
  let D := (YSigma (S := S) m n Yc σ).toFinset
  have hb : (μ, x) ∈ innerBondsIn D :=
    RepArgs.mem_innerBondsIn_of_isInteriorBond (by rwa [Set.coe_toFinset])
  have hbD {b : Fin 4 × Site (SequenceAverages.N0 S)} (h₁ : b ∈ bondsIn D) :
      b.2 ∈ bondsOf (YSigma (S := S) m n Yc σ) b.1 :=
    ⟨Set.mem_toFinset.1 (mem_bondsIn.1 h₁).1, Set.mem_toFinset.1 (mem_bondsIn.1 h₁).2⟩
  obtain ⟨X₀, hX, -, heq⟩ := h.exists_argument
  have hv := E.gradientValue_eq_products Yc σ s Φ X
    (fun b h₁ ↦ G.carrier_le_lieCStabilizer (h.config_mem _ _ (hbD h₁)))
    (fun b h₁ ↦ heq _ _ (hbD h₁) ▸ hX _ _) hb
  have hp {i : Fin 4} (hiμ : i ≠ μ) {y} (hy : y = x ∨ y = x - unit _ i) :
      PlaqIn (YSigma (S := S) m n Yc σ) i μ y := by
    rcases hy with rfl | rfl
    exacts [plaqIn_swap (hi.2 i hiμ).1, plaqIn_swap (hi.2 i hiμ).2]
  simp only [Pi.sub_apply, Pi.add_apply, hv, firstTransposeArg, sub_add_cancel]
  rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  refine (norm_hessRealRemainder_le_on hG (a0_pos S) hJ
    (fun b h₁ ↦ G.unitary _ (h.config_mem _ _ (hbD h₁))) hb
    (fun _ hiμ _ hy ↦ h.plaq_le _ _ _ (hp hiμ hy))
    (fun _ hiμ _ hy ↦ (le_div_iff₀' (pow_pos hJ 2)).2 (h.curl_le _ _ _ (hp hiμ hy)))).trans ?_
  have h₁ : (a0 S / J) ^ 3 ≤ ε :=
    (pow_le_of_le_one (div_pos (a0_pos S) hJ).le ((div_le_one hJ).2 ha) (by norm_num)).trans hε
  have hC := mul_nonneg (sq_nonneg C) h.nonneg
  rw [← mul_assoc, ← pow_succ] at hC
  calc
    _ = 3 * √N ^ 3 * (C ^ 3 * δ) * (δ ^ 2 * (a0 S / J) ^ 3) := by ring
    _ ≤ 3 * √N ^ 3 * (C ^ 3 * δ) * ε :=
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by have := a0_pos S; positivity)
        (pow_le_one₀ hδ hδ₁)).trans h₁) (by positivity)
    _ = _ := by ring

end ParameterFamilies

namespace TwoRunStep

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}

local notation "liftT" => firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U

/-- The tensor representation in Supplement `eq:tensor-form` takes values in `𝔤ᶜ`. -/
private theorem IsTensorFormNear.mem_lieC {g v Υ q x₀ R δ B η}
    (h : T.IsTensorFormNear g v Υ q x₀ R δ B η) (μ : Fin 4) {x}
    (hx : dist (T.A.ef x) (T.A.ef x₀) ≤ R) : g μ x ∈ G.lieC := by
  rw [← Ad_inv_Ad (v x) (g μ x), h.eq μ x hx]
  refine G.Ad_mem_lieC_of_mem (G.carrier.inv_mem (h.mem x))
    ((G.lieCSubmodule hG).add_mem ?_ (h.value_mem μ x hx))
  refine (G.lieCSubmodule hG).sum_mem fun ρ _ ↦ ?_
  simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one, Ad_one]
  exact (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sub_mem (h.tensor_mem ρ μ _) (h.tensor_mem ρ μ x))

/-- The value entry of run A is Lie valued on the enlargement of `Z^A(σ)` under the local
field conditions and representation of Supplement `eq:gradient-representation`. -/
private theorem HasGradientSources.gradientValue_mem_lieC (h : T.HasGradientSources Yc σ s A')
    {e : ℝ} (ha : T.famA.IsSmallArgumentAt Yc σ s T.quadA
      (T.shiftedArgument Yc σ s A') T.spacing e)
    (μ : Fin 4) {x : Site (SequenceAverages.N0 T.A)}
    (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) :
    (T.gradientSourceA Yc σ s A').2.2 μ x ∈ G.lieC := by
  obtain ⟨X, hX, -, heq⟩ := ha.exists_argument
  have hA (i y) (hy : y ∈ bondsOf (T.sitesA Yc σ) i) :
      T.shiftedArgument Yc σ s A' i y ∈ G.lieC := heq i y hy ▸ hX i y
  have hp {y} (hy : dist (T.A.ef y) (T.A.ef x) ≤ a0 T.A) :=
    ParameterFamilies.plaqIn_of_dist_enlargement (E := T.famA)
      T.termsA.three_le T.twelve_le_L hx hy
  have hu (y) (hy : dist (T.A.ef y) (T.A.ef x) ≤ a0 T.A) (i) :=
    ha.config_mem i y ⟨(hp hy i i).1, (hp hy i i).2.1⟩
  have hK (y) (hy : dist (T.A.ef y) (T.A.ef x) ≤ a0 T.A) (i) :
      (T.gradientSourceA Yc σ s A').1 i μ y ∈ G.lieC :=
    (curl_mem_and_swap (hG := hG) (a := aC T.A)
      (W := T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) (hu y hy)
      (fun j ↦ hA j y ⟨(hp hy j j).1, (hp hy j j).2.1⟩)
      (fun j k ↦ hA j _ ⟨(hp hy k j).2.1, (hp hy k j).2.2.2⟩) i μ).1
  have hd (i) : dist (T.A.ef (x - unit _ i)) (T.A.ef x) ≤ a0 T.A := by
    have h₁ := WalkFamilies.dist_ef_add_unit (S := T.A) (x - unit _ i) i
    rwa [sub_add_cancel, dist_comm] at h₁
  have hN : T.famA.gradientForm Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x =
      Ds2 (aC T.A) T.quadA.U (T.gradientSourceA Yc σ s A').1 μ x +
        D0 (aC T.A) T.quadA.U 0 μ x + (T.gradientSourceA Yc σ s A').2.2 μ x :=
    h.runA μ x (ParameterFamilies.isInteriorBond_of_mem_enlargement
      T.termsA.three_le T.twelve_le_L hx μ)
  rw [WalkFamilies.D0_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at hN
  rw [eq_sub_of_add_eq' hN.symm]
  exact (G.lieCSubmodule hG).sub_mem (gradRep_mem hG _ μ x _)
    (Ds2_mem_lieC hG (fun i ↦ hu _ (hd i) i) fun i _ ↦
      ⟨hK x (by rw [dist_self]; exact (a0_pos T.A).le) i, hK _ (hd i) i⟩)

/-- The transpose lift preserves Lie values near `Z^B(σ)` (Supplement `lem:form-lift`). -/
private theorem IsParameter.firstFormLiftT_mem_lieC (hs : T.IsParameter Yc σ s)
    (hα : 4096 * √N * T.α ≤ 1) {F : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hF : ∀ i z, F i z ∈ G.lieC) (μ : Fin 4) {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ T.spacing) :
    liftT F μ x ∈ G.lieC := by
  obtain ⟨p, hp, hd⟩ := hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hP := T.curvature
  rw [T.shift.curvature_eq] at hP
  obtain ⟨hω₀, hω⟩ := T.plaqThreshold_bounds hα
  have heq := firstFormLiftT_apply_cast (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    T.quadB.U F μ y
  rw [heq]
  refine straightLiftT_mem_lieC (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1)
    (j := 0) (y := y) hG (Nat.succ_pos _) T.gauge hω₀ hω ?_ (fun i z _ ↦ hF i z) μ
  exact hP.mono (fun z hz ↦ hs.fine_mem_of_dinf_up_le hp (j := 5) (y := y)
    (dinf_le_of_mem_boxR_of_bounds hz (by intro i; push_cast; exact ⟨le_rfl, le_rfl⟩))
    (by push_cast; linarith only [hd, T.a0_le_spacing, T.spacing_pos])) le_rfl

variable (hG ν) in
/-- Local form of Supplement `lem:form-lift` for the value entry. At a site within `a_n` of
`Z^B(σ)`, only the bound on the fine form within `5a_n` of the site is needed. -/
theorem exists_norm_firstFormLiftT_apply_le_of_near :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)),
        (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ T.spacing) →
      ∀ (F : Form1 N (SequenceAverages.N0 T.shift.fine)) (M : ℝ), 0 ≤ M →
        (∀ i z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * T.spacing →
          T.spacing ^ 3 * ‖F i z‖ ≤ M) →
        T.spacing ^ 3 * ‖firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k)
          T.quadB.U F μ x‖ ≤ C * M := by
  obtain ⟨c, hc, C, hC, H⟩ := IsLocalShift.exists_value_sourceMap_le N ν.L
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs μ x hx F M hM hF ↦ ?_⟩
  obtain ⟨p, hp, hd⟩ := hx
  have h := H T.shift T.L_eq T.E_eq T.n (T.Ω_eq _ le_rfl) T.Ω_succ_eq T.quadB.U T.gauge.gauge
    {T.A.ef x} {w | dist w (T.A.ef x) ≤ 5 * T.spacing} (fun _ h w hw ↦ h ▸ hw) T.α T.α_nonneg hT
    (T.curvature.mono (fun w hw ↦ hs.fine_mem_of_dist_zB hp
      ((dist_triangle _ _ _).trans ((add_le_add hw hd).trans (by linarith [T.spacing_pos]))))
      le_rfl) (-3) (0, 0, F)
  have h₁ := (retainedTripleSet_value_site _ _ _ _ μ x rfl).trans h
  rw [landauSiteWeight, one_mul, T.vectorBlockSpacing_A, neg_neg, Real.rpow_ofNat] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left (Real.sSup_le ?_ hM) hC)
  rintro _ ⟨i, z, hz, rfl⟩
  rw [landauSiteWeight, one_mul, T.vectorBlockSpacing_B, neg_neg, Real.rpow_ofNat]
  exact hF i z hz

/-- Expansion of the local products in Supplement `prop:two-run-gradients`. -/
private theorem productDefect_eq_products :
    T.productDefect Yc σ s A' =
      liftT (bondProduct (gradientCoeff (aC T.shift.fine) T.quadB.U
          (T.famB.unshift Yc σ s T.quadB A'))
          (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A')) -
        bondProduct (hessCommCoeff T.quadB.U A') (curv (aC T.shift.fine) hG T.quadB.U)) -
      (bondProduct (gradientCoeff (aC T.A) T.quadA.U
          (T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A')))
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))) -
        bondProduct (hessCommCoeff T.quadA.U (T.shiftedArgument Yc σ s A'))
          (curv (aC T.A) hG T.quadA.U)) := by
  rw [productDefect_eq_firstProductDefect_sub, firstProductDefect_eq_localProductDefect,
    localProductDefect_eq, localProductDefect_eq, localProductCoeff_true, localProductCoeff_true,
    localProductCoeff_false, localProductCoeff_false, expMul_zero_left, expMul_zero_left,
    ← T.shift.firstFormLiftT_eq, ← T.shift.firstFormLiftT_eq, sub_sub_sub_comm]
  exact congrArg (· - _) (map_sub _ _ _).symm

/-- The two real remainders and the two differences of transposes bound the part left
after subtracting the local products (Supplement `prop:two-run-gradients`). -/
private theorem norm_value_defect_le (T : TwoRunStep hG ν)
    (L : Form1 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 T.A))
    {pB uB vB gB : Form1 N (SequenceAverages.N0 T.shift.fine)}
    {pA uA vA gA : Form1 N (SequenceAverages.N0 T.A)}
    {a b c : ℝ} {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hu : landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) (L uB - uA) ≤ c)
    (hv : landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) (L vB - vA) ≤ c)
    (ha : T.spacing ^ 3 * ‖(pA + vA + uA - gA) μ x‖ ≤ a)
    (hb : T.spacing ^ 3 * ‖L (pB + vB + uB - gB) μ x‖ ≤ b) :
    T.spacing ^ 3 * ‖(L pB - pA - (L gB - gA)) μ x‖ ≤ b + a + (c + c) := by
  have hsite (F : Form1 N (SequenceAverages.N0 T.A))
      (hF : landauValueNorm (S := T.A) (fun _ ↦ 1) (-3) F ≤ c) :
      T.spacing ^ 3 * ‖F μ x‖ ≤ c := by
    have h := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := T.A) 3 F μ x
    rw [T.vectorBlockSpacing_A, Nat.cast_ofNat] at h
    exact h.trans hF
  have heq : L pB - pA - (L gB - gA) =
      L (pB + vB + uB - gB) - (pA + vA + uA - gA) -
        ((L vB - vA) + (L uB - uA)) := by
    rw [map_sub, map_add, map_add]
    abel
  rw [heq, Pi.sub_apply, Pi.sub_apply]
  have ht := (pow_pos T.spacing_pos 3).le
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht).trans ?_
  rw [mul_add]
  apply add_le_add
  · simp only [Pi.sub_apply]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht).trans
      (by rw [mul_add]; exact add_le_add hb ha)
  · rw [Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans
      (by rw [mul_add]; exact add_le_add (hsite _ hv) (hsite _ hu))

/-- Cut off the value difference on the sites read by Supplement `eq:two-run-gradient-triple`.
Only the local Lie and size conditions on the remainder are needed. -/
private theorem IsParameter.exists_value_cutoff (hs : T.IsParameter Yc σ s)
    (p g : Form1 N (SequenceAverages.N0 T.A)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      (p - g) μ x ∈ G.lieC ∧ T.spacing ^ 3 * ‖(p - g) μ x‖ ≤ M) :
    ∃ q : Form1 N (SequenceAverages.N0 T.A),
      RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) (0, 0, q) ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β (0, 0, q) ≤ M ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        q μ x + g μ x = p μ x := by
  let P : Fin 4 → Site (SequenceAverages.N0 T.A) → Prop :=
    fun _ x ↦ ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A
  let q := Form1.cutOff P (p - g)
  have h₀ := (G.lieCSubmodule hG).zero_mem
  have hq (μ x) : q μ x ∈ G.lieC ∧ T.spacing ^ 3 * ‖q μ x‖ ≤ M :=
    Form1.cutOff_apply_mem (S := {Z | Z ∈ G.lieC ∧ T.spacing ^ 3 * ‖Z‖ ≤ M})
      (A := p - g) (P := P) ⟨h₀, by rwa [norm_zero, mul_zero]⟩ h μ x
  refine ⟨q, ⟨⟨fun _ _ _ ↦ h₀, by simp, fun _ ↦ h₀, fun μ x ↦ (hq μ x).1⟩, ?_⟩, ?_, ?_⟩
  · refine fun x hx ↦ ⟨fun _ _ ↦ rfl, rfl, fun μ ↦ Form1.cutOff_apply_of_notMem (P := P) ?_⟩
    rintro ⟨z, hz, hd⟩
    exact hx (hs.mem_region_of_dist_zA ⟨z, hz, hd.trans (by linarith [T.a0_le_spacing])⟩)
  · unfold retainedTripleSetSourceNorm
    refine (add_le_add (add_le_add (retainedTripleSetHolder_zero _ _ _ _ _).le
      (retainedTripleSetHolder_zero _ _ _ _ _).le) ?_).trans_eq (by rw [zero_add, zero_add])
    refine Real.sSup_le ?_ hM
    rintro _ ⟨μ, x, -, rfl⟩
    rw [landauSiteWeight, one_mul, T.vectorBlockSpacing_A, neg_neg, Real.rpow_ofNat]
    exact (hq μ x).2
  · intro μ x hx
    unfold q
    rw [Form1.cutOff_apply_of_mem (P := P) hx, Pi.sub_apply, Pi.sub_apply, sub_add_cancel]

variable (hG) in
/-- The small part of the value entry in Supplement `prop:two-run-gradients`. We subtract
the local products within `4a₀` of `Z^A(σ)`, extend by zero and bound the resulting source
in `Y(σ)` for `eq:two-run-gradient-triple`. Linearising numbers and operator closeness are
assumed here (expected from `def:two-run-step` and `lem:two-run-parameter-operators`). -/
theorem exists_value_defect (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) {D : ℝ}
    (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∃ p : Form1 N (SequenceAverages.N0 T.A),
        RetainedTripleSetLieSource (S := T.A) (G := G)
          (ParameterFamilies.region T.A T.m T.n Yc σ) (0, 0, p) ∧
        retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
          T.quadA.U (fun _ ↦ 1) ν.β (0, 0, p) ≤ C * T.ε * (T.α + T.γ + T.normB A') ∧
        ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
          p μ x + T.productDefect Yc σ s A' μ x =
            (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).2.2 μ x -
              (T.gradientSourceA Yc σ s A').2.2 μ x := by
  obtain ⟨cA, hcA, A, hA, HA⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  obtain ⟨cB, hcB, B, hB, HB⟩ := exists_isSmallArgumentAt_B hG ν hν
  obtain ⟨cL, hcL, L, hL, HL⟩ := exists_norm_firstFormLiftT_apply_le_of_near hG ν
  obtain ⟨cP, hcP, _, _, HP⟩ := exists_isTensorFormNear_productDefect hG hGc hν hD
  obtain ⟨cS, hcS, HS⟩ := exists_hasGradientSources_of_isClosed hG hGc hν
  obtain ⟨cT, hcT, C, hC, HT⟩ := exists_transposeTerms_sub_le hG hGc hν hD
  have hN : 0 < (4096 * √N : ℝ) := by have := NeZero.pos N; positivity
  refine ⟨min (min (min cA cB) (min cL cP)) (min (min cS cT) (min (1 / 2) (1 / (4096 * √N)))),
    by positivity, L * (3 * √N ^ 3 * B ^ 3) + 3 * √N ^ 3 * A ^ 3 + (C + C), by positivity,
    fun T hT Yc σ s hs him hcl A' hA' hr ↦ ?_⟩
  simp only [le_min_iff] at hT hr
  obtain ⟨⟨⟨ha, hb⟩, hl, hp⟩, ⟨hu, ht⟩, hsum, hα⟩ := hT
  obtain ⟨⟨⟨ra, rb⟩, -, rp⟩, ⟨ru, rt⟩, rsum, -⟩ := hr
  have hγ := T.γ_nonneg
  have hε := T.ε_pos.le
  have hδ := add_nonneg (add_nonneg T.α_nonneg hγ) (T.normB_nonneg A')
  have hδ₁ : T.α + T.γ + T.normB A' ≤ 1 := by linarith only [hsum, rsum]
  have hsmall : 4096 * √N * T.α ≤ 1 :=
    (le_div_iff₀' hN).mp (by linarith only [hα, hγ])
  have hA'c (μ x) := G.lie_subset_lieC (hA' μ x)
  have hsrc := HS T (by linarith only [hu, hγ]) Yc σ s hs A' hA'c ru
  have hdataA := HA T ha Yc σ s hs him A' hA' ra
  have hdataB := HB T (by linarith only [hb, hγ]) Yc σ s hs him A' hA' rb
  obtain ⟨h₁, h₂⟩ := HT T ht Yc σ s hs him hcl A' hA' rt
  refine hs.exists_value_cutoff
    ((T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).2.2 -
      (T.gradientSourceA Yc σ s A').2.2) (T.productDefect Yc σ s A') (by positivity) ?_
  intro μ x hx
  have hxA := mem_enlargement_of_dist hx
  have hxB : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ T.spacing := by
    obtain ⟨p, h, hd⟩ := hx
    exact ⟨p, zA_subset_zB hs h, hd.trans (by linarith [T.thirteen_mul_a0_le_spacing, a0_pos T.A])⟩
  constructor
  · obtain ⟨v, -, Υ, q, hg⟩ := HP T (by linarith only [hp, hγ]) Yc σ s hs him hcl A' hA' rp x hxB
    have hmem := (hsrc.lieSourceB hA'c).2.2.2
    exact (G.lieCSubmodule hG).sub_mem
      ((G.lieCSubmodule hG).sub_mem (hs.firstFormLiftT_mem_lieC hsmall hmem μ hxB)
        (hsrc.gradientValue_mem_lieC hdataA μ hxA))
      (hg.mem_lieC μ (x := x) (by rw [dist_self]; have := T.spacing_pos; positivity))
  have hRA := hdataA.norm_value_remainder_le T.spacing_pos hδ hδ₁ T.a0_le_spacing
    T.a0_div_spacing_le_ε (ParameterFamilies.isInteriorBond_of_mem_enlargement
      T.termsA.three_le T.twelve_le_L hxA μ)
  have hnear {z : Site (SequenceAverages.N0 T.shift.fine)}
      (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * T.spacing) :
      T.shift.fine.ef z ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ) := by
    obtain ⟨p, h, hd⟩ := hxB
    have hL₀ : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
    exact T.isFullB.mem_enlargement_of_dist h ((dist_triangle _ _ _).trans
      ((add_le_add hz hd).trans (by
        rw [show sp T.shift.fine.L T.shift.fine.k (T.n + 1 + 1) = _ from
          T.A.sp_shift (T.n + 1), SeqDom.sp_succ,
          ← show T.spacing = sp T.A.L T.A.k T.n from rfl]
        linarith only [mul_le_mul_of_nonneg_right hL₀ T.spacing_pos.le, T.spacing_pos])))
  have hRB (i z) (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * T.spacing) :=
    hdataB.norm_value_remainder_le T.spacing_pos hδ hδ₁ T.a0_fine_le_spacing
      ((div_le_div_of_nonneg_right T.a0_fine_le_a0 T.spacing_pos.le).trans T.a0_div_spacing_le_ε)
      (ParameterFamilies.isInteriorBond_of_mem_enlargement T.termsB.three_le T.twelve_le_L
        (hnear hz) i)
  have hLB := HL T (by linarith only [hl, hγ]) Yc σ s hs μ x hxB _
    (3 * √N ^ 3 * B ^ 3 * T.ε * (T.α + T.γ + T.normB A')) (by positivity) hRB
  rw [productDefect_eq_products]
  exact (norm_value_defect_le T _ h₁ h₂ hRA hLB).trans_eq (by ring)

end TwoRunStep

end CoreLean.WilsonLoop
