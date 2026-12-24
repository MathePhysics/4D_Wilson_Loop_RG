module

public import CoreLean.RetainedSupportSetting

@[expose] public section

/-! Physical restriction, including stationarity on the supported kernel. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet LayerBump ConcretePairing PairConcrete RetainedGauge SupportCont
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

theorem supportedConfigValue_restrictSupport (W : Set Fine) (U : Cfg) :
    supportedConfigValue S W (restrictSupport S W U) = currentSupportExtension S W U := by
  funext i x
  by_cases hx : x ∈ bondsOf W i
  · have hb : (i, x) ∈ supportBondSet S W := hx
    simp [supportedConfigValue, restrictSupport, currentSupportExtension, hb, hx]
  · have hb : (i, x) ∉ supportBondSet S W := hx
    simp [supportedConfigValue, currentSupportExtension, hb, hx]

/-- On a full plaquette star, the supported current is the physical current. -/
theorem supportCurrent_eq_at_star (hG : G.LieInput) (W : Set Fine) (U : Cfg)
    (i : Fin 4) (x : Fine) (hx : Six (PlaqIn W) i x) :
    supportCurrent S hG W U i x = current (aC S) hG U i x := by
  unfold supportCurrent current Ds2
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : κ = i
  · simp [hκ]
  · have h := hx κ hκ
    simp only [if_pos hκ, Dbw, supportCurvature, if_pos h.1, if_pos h.2]

/-- The masked current agrees in the physical pairing with the original
current on forms that vanish on the scale-zero bonds. -/
theorem support_active_pairing (hG : G.LieInput) (W : Set Fine) (hW : SupportCollar S W)
    (U : Cfg) (A : Form) (hA : ∀ i x, (i, x) ∉ supportInteriorBonds S → A i x = 0) :
    pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W (restrictSupport S W U))) =
      pairForm1 (aC S) A (current (aC S) hG U) := by
  rw [supportedConfigValue_restrictSupport S W U, pairForm1_apply', pairForm1_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wpair_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (i, x) ∈ supportInteriorBonds S
  · rw [currentSupportExtension_current S hG i x,
      supportCurrent_eq_at_star S hG W U i x (support_active_current_inside S hW i x h)]
  · rw [hA i x h]
    simp [ntr]

/-- The supported and global kernels agree on forms supported on the
physical bonds of the support. -/
theorem support_Qseq_kernel_iff (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (A : Form)
    (hA : ∀ i x, x ∉ bondsOf W i → A i x = 0) :
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      Qseq S (fun _ => True) logUnit (supportedConfigValue S W (restrictSupport S W U)) A c = 0) ↔
    Qseq S (fun _ => True) logUnit U A = 0 := by
  let U₀ := supportedConfigValue S W (restrictSupport S W U)
  have he (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
      Qseq S (fun _ => True) logUnit U₀ A c = Qseq S (fun _ => True) logUnit U A c := by
    apply support_Qseq_local S hW hRM _ _ _ A c hc
    intro i x hx
    have h : (i, x) ∈ supportBondSet S W := hx
    simp [U₀, supportedConfigValue, restrictSupport, h]
  constructor
  · intro h
    funext c
    by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
    · rw [← he c hc, h c hc]
      rfl
    · have hs : c.scale = 0 := by
        by_contra hd
        exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero hd))
      have hOff : initialFine S c ∉ bondsOf W c.val.2.2 :=
        fun hy => hc ((support_zero_row_retained S c hs).mpr hy)
      rw [Qseq_scale_zero _ _ _ _ _ _ hs]
      exact hA _ _ hOff
  · intro h c hc
    rw [he c hc, h]
    rfl

/-- Criticality is preserved and reflected by restriction. -/
theorem retained_support_critical_iff (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) :
    CriticalField S hG U ↔ SupportedCriticalField S hG W (restrictSupport S W U) := by
  have hOff (A : Form) (hQ : Qseq S (fun _ => True) logUnit U A = 0) (i : Fin 4) (x : Fine)
      (h : (i, x) ∉ supportInteriorBonds S) : A i x = 0 := by
    rw [← support_Qseq_exterior S U A i x h, hQ]
    rfl
  constructor
  · intro h A hA hAW hQ
    have hQU := (support_Qseq_kernel_iff S W hW hRM U A hAW).mp hQ
    rw [support_active_pairing S hG W hW U A (hOff A hQU)]
    exact h A hA hQU
  · intro h A hA hQ
    have hAW (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf W i) : A i x = 0 :=
      hOff A hQ i x (fun ht => hx (support_active_subset S hW ht))
    have hQW := (support_Qseq_kernel_iff S W hW hRM U A hAW).mpr hQ
    rw [← support_active_pairing S hG W hW U A (hOff A hQ)]
    exact h A hA hAW hQW

/-- Restriction is a bijection of the physical regular data fibres, carries
the action up to an additive constant, and preserves the two variational
conditions. -/
theorem retained_support_restriction (hG : G.LieInput) :
    RetainedSupportRestrictionTheorem hG := by
  intro S W hW hRM V ε U D DW hε hU
  obtain ⟨hMem, hBij, hAction, hMin⟩ := retained_support_regular_action S hG W hW hRM V hε.le U hU
  exact ⟨hMem, hBij, hAction, retained_support_critical_iff S hG W hW hRM U, hMin⟩

end

end CoreLean.RetainedVariational
