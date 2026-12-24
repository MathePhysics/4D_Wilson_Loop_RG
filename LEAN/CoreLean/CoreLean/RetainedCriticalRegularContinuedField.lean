module

public import CoreLean.RetainedCriticalRegularDomain
public import CoreLean.RetainedMinimalOrbitCover

@[expose] public section

/-! Regularity of the field extended from the observation box. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages RetainedGauge LatticeKappa
  PairConcrete SupportCont WalkLocal BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The positive-scale plaquettes and currents keep their original
bounds through continuation. The scale-zero bound uses the links
in the chosen axial gauge. -/
theorem critical_regular_continued_field_regular_on (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (t : ℕ) (_htk : t ≤ T.k) (hEmpty : ∀ n, t < n → T.Ω n = ∅)
    (hFirst : ∀ x : Fine[T], T.ef x ∈ T.Ω 1 →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω (t - 1))
    (hTop : ∀ x : Fine[T], T.ef x ∈ T.Ω t →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t)
    (U : Cfg[S]) (Z : Set (Fine[S])) {α β δ : ℝ} (hU : IsGField G U)
    (hReg : RetainedBaseFieldBounds hG Z U α)
    (hα : α ≤ δ) (_hβ : 0 ≤ β) (hPlaqBudget : 4 * β ≤ δ) (hCurrentBudget : 24 * N * β ≤ δ)
    (B : CoverGridBox) (width margin : ℕ) (hClear : (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)))
    (hRoom : ∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 →
      (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = y)
    (hZ : ∀ x ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 S) x ∈ Z)
    (w : Fine[T] → Matˣ) (hw : ∀ x, w x ∈ G.carrier) :
    let W := gaugedCoverExtension (B.fineSites width margin)
      (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    (∀ i x, ‖(W i x : Mat) - 1‖ ≤ β) → RegularField T hG W δ := by
  intro W hLinks
  let n := SequenceAverages.N0 T
  let P := B.fineSites width margin
  let V := fun i x => U i (reduceCover (SequenceAverages.N0 S) x)
  let V₀ := coverFieldOnTorus n P V
  let red := criticalRegularSequenceReduction S T hL hk hm 0
  have hn := critical_regular_sequence_period_dvd S T hL hk hm 0
  have hRed (x : CoverSite) : red (reduceCover n x) = reduceCover (SequenceAverages.N0 S) x :=
    critical_regular_periodReduction_cover hn x
  have hPInj : Set.InjOn (reduceCover n) P :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  have hW := gaugedCoverExtension_mem P V G (fun i x _ _ => hU i _) w hw
  have hGlobal := global_regular_of_link_bounds G hG W hW (aC T) β
    (fun i x => (hs_le_opNorm (NeZero.pos N) _).trans (hLinks i x))
  have hRead := critical_regular_auxiliary_gauge_readings hG hComplex S T hL.symm hk.symm U P w hw hPInj
  have hPlaques := (critical_regular_auxiliary_readings hG S T hL.symm hk.symm U P hPInj).1
  obtain ⟨K, Q, -, hKP, hCover, -, -, hSix⟩ :=
    critical_regular_auxiliary_support T t B width margin hClear hInj hRoom
  have hCovered (j : ℕ) (hj : 1 ≤ j) (i : Fin 4) (x : Fine[T])
      (hx : T.ef x ∈ T.Ω j) : ∃ z ∈ K, reduceCover n z = x :=
    hCover i x (Or.inl (T.mem_toDomSeq_Ω.mpr (T.Ω_anti hj hx)))
  have hDomain (j : ℕ) (hj : 1 ≤ j) (x : Fine[T]) (hx : T.ef x ∈ T.Ω j) :
      S.ef (red x) ∈ S.Ω j := by
    by_cases ht : j = t
    · simpa only [ht] using hTop x (ht ▸ hx)
    by_cases hlt : j < t
    · exact S.Ω_anti (by omega : j ≤ t - 1) (hFirst x (T.Ω_anti hj hx))
    rw [hEmpty j (by omega)] at hx
    exact hx.elim
  have hRedStep (i : Fin 4) (x : Fine[T]) : red (x + unit _ i) = red x + unit _ i :=
    critical_regular_sequence_reduction_unit S T hL hk hm 0 x i
  have hZPlaq (i k : Fin 4) (x : CoverSite) (hx : CoverPlaqIn P i k x) :
      PlaqIn Z i k (reduceCover (SequenceAverages.N0 S) x) := by
    refine ⟨hZ x hx.1, ?_, ?_, ?_⟩
    · rw [← reduceCover_step]; exact hZ _ hx.2.1
    · rw [← reduceCover_step]; exact hZ _ hx.2.2.1
    · rw [← reduceCover_step, ← reduceCover_step]; exact hZ _ hx.2.2.2
  have ha : a0 T = a0 S := congrArg₂ eta hL.symm hk.symm
  refine ⟨hW, ?_⟩
  intro j hj
  cases j with
  | zero =>
    have hsp : sp T.L T.k 0 = a0 T := by simp [sp, a0]
    have haC : ‖aC T‖ = a0 T := by rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos T).le]
    refine ⟨fun i k x _ _ => (hGlobal.1 i k x).trans ?_, fun i x _ _ => ?_⟩
    · rw [hsp, div_self (a0_pos T).ne', one_pow, mul_one]
      exact hPlaqBudget
    · rw [hsp]
      have h := hGlobal.2 i x
      rw [haC] at h
      exact h.trans (div_le_div_of_nonneg_right hCurrentBudget (pow_nonneg (a0_pos T).le _))
  | succ j =>
    have hsp : sp T.L T.k (j + 1) = sp S.L S.k (j + 1) := congrArg₂ (fun l k => sp l k (j + 1)) hL.symm hk.symm
    have hjS : j + 1 ≤ S.k := hj.trans_eq hk.symm
    have hPos : 0 < sp S.L S.k (j + 1) := Lattices.sp_pos S.Lpos _
    refine ⟨?_, ?_⟩
    · intro i k x hik hx
      obtain ⟨z, hz, rfl⟩ := hCovered (j + 1) (Nat.succ_pos j) i x hx.1
      have hpc := (hSix k z hz i hik).1
      let y := reduceCover n z
      have hAgree : BondsAgree W (V₀.gauge w) i k y := gaugedCoverExtension_bondsAgree P V w i k z hpc
      have he : plaq W i k y = plaq (V₀.gauge w) i k y := by
        rw [plaq_eq, plaq_eq, hAgree.1, hAgree.2.1, hAgree.2.2.1, hAgree.2.2.2]
      rw [he, plaq_gauge, show plaq V₀ i k y = _ from hPlaques i k z hpc]
      change hs (Ad (w y) (plaq U i k (reduceCover (SequenceAverages.N0 S) z) : Mat) - 1) ≤ _
      rw [Ad_sub_one, GaugeGroup.hs_Ad (hw y), hsp, ha, ← hRed]
      have hz' : PlaqIn (S.ef ⁻¹' S.Ω (j + 1)) i k (red y) := by
        refine ⟨hDomain _ (Nat.succ_pos j) _ hx.1, ?_, ?_, ?_⟩
        · rw [Set.mem_preimage, ← hRedStep]; exact hDomain _ (Nat.succ_pos j) _ hx.2.1
        · rw [Set.mem_preimage, ← hRedStep]; exact hDomain _ (Nat.succ_pos j) _ hx.2.2.1
        · rw [Set.mem_preimage, ← hRedStep, ← hRedStep]; exact hDomain _ (Nat.succ_pos j) _ hx.2.2.2
      have hSupport := hZPlaq i k z hpc
      rw [← hRed] at hSupport
      have hBoth (u : Fine[S]) (hu : u ∈ Z) (hu' : u ∈ S.ef ⁻¹' S.Ω (j + 1)) :
          u ∈ Z ∩ S.toDomSeq.Ω (j + 1) := ⟨hu, S.mem_toDomSeq_Ω.mpr hu'⟩
      exact ((hReg _ hjS).1 i k (red y)
        ⟨hBoth _ hSupport.1 hz'.1, hBoth _ hSupport.2.1 hz'.2.1,
          hBoth _ hSupport.2.2.1 hz'.2.2.1, hBoth _ hSupport.2.2.2 hz'.2.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
    · intro i x hx hx'
      obtain ⟨z, hz, rfl⟩ := hCovered (j + 1) (Nat.succ_pos j) i x hx
      rw [hRead.2 i z (hSix i z hz), GaugeGroup.opNorm_Ad (hw _), hsp, ← hRed]
      have h₀ := hDomain (j + 1) (Nat.succ_pos j) _ hx
      have h₁ := hDomain (j + 1) (Nat.succ_pos j) _ hx'
      rw [hRedStep] at h₁
      have hStar : Six (PlaqIn Z) i (red (reduceCover n z)) := by
        intro k hk'
        obtain ⟨hp, hp'⟩ := hSix i z hz k hk'
        rw [hRed]
        refine ⟨hZPlaq k i z hp, ?_⟩
        have he : reduceCover (SequenceAverages.N0 S) (z - coverUnit k) =
            reduceCover (SequenceAverages.N0 S) z - unit _ k := by
          apply (eq_sub_iff_add_eq).mpr
          rw [← reduceCover_step, sub_add_cancel]
        rw [← he]
        exact hZPlaq k i _ hp'
      have hZ₀ : red (reduceCover n z) ∈ Z := hRed z ▸ hZ z (hKP hz)
      have hZ₁ : red (reduceCover n z) + unit _ i ∈ Z := by
        have hk : i + 1 ≠ i := by
          intro he
          have he' : i + 1 = i + 0 := by simpa only [add_zero] using he
          exact one_ne_zero (add_left_cancel he')
        have h := (hSix i z hz (i + 1) hk).1
        have hm := hZ _ h.2.2.1
        rwa [← hRed, reduceCover_step, hRedStep] at hm
      exact ((hReg _ hjS).2 i _ ⟨hZ₀, S.mem_toDomSeq_Ω.mpr h₀⟩
        ⟨hZ₁, S.mem_toDomSeq_Ω.mpr h₁⟩ hStar).trans
        (div_le_div_of_nonneg_right hα (pow_nonneg hPos.le _))

/-- The positive-scale plaquettes and currents keep their original
bounds through continuation. The scale-zero bound uses the links
in the chosen axial gauge. -/
theorem critical_regular_continued_field_regular (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (t : ℕ) (_htk : t ≤ T.k) (hEmpty : ∀ n, t < n → T.Ω n = ∅)
    (hFirst : ∀ x : Fine[T], T.ef x ∈ T.Ω 1 →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω (t - 1))
    (hTop : ∀ x : Fine[T], T.ef x ∈ T.Ω t →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t)
    (U : Cfg[S]) {α β δ : ℝ} (hReg : RegularField S hG U α)
    (hα : α ≤ δ) (_hβ : 0 ≤ β) (hPlaqBudget : 4 * β ≤ δ) (hCurrentBudget : 24 * N * β ≤ δ)
    (B : CoverGridBox) (width margin : ℕ) (hClear : (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)))
    (hRoom : ∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 →
      (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = y)
    (w : Fine[T] → Matˣ) (hw : ∀ x, w x ∈ G.carrier) :
    let W := gaugedCoverExtension (B.fineSites width margin)
      (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    (∀ i x, ‖(W i x : Mat) - 1‖ ≤ β) → RegularField T hG W δ := by
  have hLoc : PlaqIn (S.ef ⁻¹' S.Ω 0) 0 1 (0 : Fine[S]) := by simp [PlaqIn, S.Ω_zero]
  have hNonneg := (hs_nonneg _).trans
    ((hReg.2 0 (Nat.zero_le S.k)).1 0 1 0 (by decide) hLoc)
  have hA : sp S.L S.k 0 = a0 S := by simp [sp, a0]
  have hα₀ : 0 ≤ α := by
    simpa only [hA, div_self (a0_pos S).ne', one_pow, mul_one] using hNonneg
  exact critical_regular_continued_field_regular_on hG hComplex S T hL hk hm t _htk hEmpty hFirst hTop
    U Set.univ hReg.1 (retained_base_bounds_of_regular hG S U hα₀ hReg)
    hα _hβ hPlaqBudget hCurrentBudget B width margin hClear hInj hRoom (fun _ _ => Set.mem_univ _) w hw

end

end CoreLean.RetainedVariational
