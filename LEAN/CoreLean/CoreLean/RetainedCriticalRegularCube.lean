module

public import CoreLean.RetainedCriticalRegularObservation
public import CoreLean.RetainedLandauBoxAuxiliary
public import CoreLean.RetainedLandauBoxRegular
public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedSupportGeometry

@[expose] public section

/-! The auxiliary observation sequence with its terminal domain clipped
to the inherited cells of the original sequence. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom Set Metric WalkLocal RetainedGauge
  LatticePaths SequenceAverages PairConcrete SupportCont

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- An enlarged observation box can retain every level through the
selected observation scale. -/
theorem critical_regular_auxiliary_box (L m₁ R mMin : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hR : 1 ≤ R) :
    ∀ (B : CoverGridBox) (k j : ℕ), j ≤ k →
      ∃ S : SeqDom, mMin ≤ S.mT ∧ RetainedBoxAuxiliaryAt L m₁ (2 * (R + 3)) R 0 B k j S ∧
        RetainedBoxAuxiliaryRoom L m₁ (2 * (R + 3)) B j S := by
  have hLp : 0 < L := by omega
  have hMargin : 2 ≤ (2 * (R + 3)) * L ^ m₁ :=
    (by omega : 2 ≤ 2 * (R + 3)).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  refine retained_box_auxiliary_at_depth_above L m₁ (2 * (R + 3)) R 0 mMin hL hOdd hMargin hR ?_
  intro k m j
  simp only [Nat.sub_zero, pow_zero, one_mul, le_refl, true_and]
  intro _ n
  have hn : 0 ≤ (R + 2 : ℝ) * boxGridSpacing L k m n :=
    mul_nonneg (by positivity) (boxGridSpacing_pos hLp).le
  have h : boxCoverRadius L k m R j n ≤ (R + 3 : ℝ) * boxGridSpacing L k m j := by
    unfold boxCoverRadius
    exact sub_le_self _ hn
  refine h.trans_eq ?_
  push_cast
  ring

/-- Keep the separated box sequence below its top layer and use only
the selected grid cells at that layer. -/
def criticalRegularClipTerminal (S : SeqDom) (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ S.k)
    (hEmpty : ∀ j, t < j → S.Ω j = ∅) (C : Set Torus[S])
    (hGrid : C ⊆ Lat (ellT S.L S.mT) (sM S t))
    (hClip : (⋃ c ∈ C, cell (sM S t) c) ⊆ S.Ω t) : SeqDom where
  __ := S
  Ω j := if j = t then ⋃ c ∈ C, cell (sM S t) c else S.Ω j
  Ω_zero := by
    rw [ite_eq_right (by omega), S.Ω_zero]
  Ω_succ j := by
    by_cases hj : j = t
    · subst j
      rw [ite_eq_right (by omega), hEmpty (t + 1) (by omega)]
      exact Set.empty_subset _
    rw [ite_eq_right hj]
    by_cases hs : j + 1 = t
    · rw [ite_eq_left hs]
      exact hClip.trans (hs ▸ S.Ω_succ j)
    rw [ite_eq_right hs]
    exact S.Ω_succ j
  Ω_top j hj := by
    rw [ite_eq_right (by omega), S.Ω_top j hj]
  cubes j hj hjk := by
    by_cases h : j = t
    · subst j
      exact ⟨C, hGrid, ite_eq_left rfl⟩
    rw [ite_eq_right h]
    exact S.cubes j hj hjk
  sep j hj hjk hx hy := by
    by_cases h : j = t
    · subst j
      rw [ite_eq_right (by omega), hEmpty (t + 1) (by omega)] at hy
      exact (Set.not_nonempty_empty hy).elim
    rw [ite_eq_right h] at hx ⊢
    by_cases hjt : j + 1 = t
    · rw [ite_eq_left hjt] at hy ⊢
      have hsub : (⋃ c ∈ C, cell (sM S t) c) ⊆ S.Ω (j + 1) := hjt.symm ▸ hClip
      have hSep := S.sep j hj hjk hx (hy.mono hsub)
      refine hSep.trans_le ?_
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine le_csInf ⟨_, a, ha, b, hb, rfl⟩ ?_
      rintro _ ⟨a', ha', b', hb', rfl⟩
      exact setDist_le ha' (hsub hb')
    rw [ite_eq_right hjt] at hy ⊢
    exact S.sep j hj hjk hx hy

/-- Below the terminal level the auxiliary sequence is the same
box sequence, and at the terminal level it reads the selected cells. -/
theorem criticalRegularClipTerminal_domains (S : SeqDom) (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ S.k)
    (hEmpty : ∀ j, t < j → S.Ω j = ∅) (C : Set Torus[S])
    (hGrid : C ⊆ Lat (ellT S.L S.mT) (sM S t))
    (hClip : (⋃ c ∈ C, cell (sM S t) c) ⊆ S.Ω t) :
    let T := criticalRegularClipTerminal S t ht htk hEmpty C hGrid hClip
    (∀ j < t, T.Ω j = S.Ω j) ∧
      T.Ω t = ⋃ c ∈ C, cell (sM S t) c ∧ ∀ j, t < j → T.Ω j = ∅ := by
  dsimp only [criticalRegularClipTerminal]
  refine ⟨fun j hj => ite_eq_right (by omega), ite_eq_left rfl, fun j hj => ?_⟩
  rw [ite_eq_right (by omega), hEmpty j hj]

variable {N : ℕ} [NeZero N]
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The extension to the auxiliary torus reads the original plaquette
and current whenever their stencils lie in the embedded covering set. -/
theorem critical_regular_auxiliary_readings {G : GaugeGroup N} (hG : G.LieInput)
    (S T : SeqDom) (hL : T.L = S.L) (hk : T.k = S.k) (U : Cfg[S]) (P : Set CoverSite)
    (hInjective : Set.InjOn (reduceCover (SequenceAverages.N0 T)) P) :
    let V := fun i x => U i (reduceCover (SequenceAverages.N0 S) x)
    let W := coverFieldOnTorus (SequenceAverages.N0 T) P V
    (∀ i ν x, CoverPlaqIn P i ν x →
      plaq W i ν (reduceCover (SequenceAverages.N0 T) x) =
        plaq U i ν (reduceCover (SequenceAverages.N0 S) x)) ∧
    ∀ i x, (∀ ν, ν ≠ i → CoverPlaqIn P ν i x ∧ CoverPlaqIn P ν i (x - coverUnit ν)) →
      current (PairConcrete.aC T) hG W i (reduceCover (SequenceAverages.N0 T) x) =
        current (PairConcrete.aC S) hG U i (reduceCover (SequenceAverages.N0 S) x) := by
  intro V W
  have ha : SequenceAverages.a0 T = SequenceAverages.a0 S := congrArg₂ eta hL hk
  refine ⟨?_, ?_⟩
  · intro i ν x hx
    exact (coverFieldOnTorus_plaquette P V hInjective i ν hx).trans
      (retained_base_cover_plaquette (S := S) U i ν x)
  · intro i x hSix
    change current (SequenceAverages.a0 T : ℂ) hG W i (reduceCover (SequenceAverages.N0 T) x) =
      current (SequenceAverages.a0 S : ℂ) hG U i (reduceCover (SequenceAverages.N0 S) x)
    rw [ha]
    exact (coverFieldOnTorus_current hG (SequenceAverages.a0 S) P V hInjective i x hSix).trans
      (retained_base_cover_current (S := S) hG U i x)

/-- The gauged observation field agrees with the original field on
embedded bonds after undoing its gauge, and the current is conjugate
where its full plaquette stencil embeds. -/
theorem critical_regular_auxiliary_gauge_readings {G : GaugeGroup N} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (S T : SeqDom)
    (hL : T.L = S.L) (hk : T.k = S.k) (U : Cfg[S]) (P : Set CoverSite)
    (w : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hw : ∀ x, w x ∈ G.carrier)
    (hInjective : Set.InjOn (reduceCover (SequenceAverages.N0 T)) P) :
    let V := fun i x => U i (reduceCover (SequenceAverages.N0 S) x)
    let W := gaugedCoverExtension P V w
    (∀ i x, x ∈ P → x + coverUnit i ∈ P →
      (W.gauge (fun y => (w y)⁻¹)) i (reduceCover (SequenceAverages.N0 T) x) =
        U i (reduceCover (SequenceAverages.N0 S) x)) ∧
    ∀ i x, (∀ ν, ν ≠ i → CoverPlaqIn P ν i x ∧ CoverPlaqIn P ν i (x - coverUnit ν)) →
      current (aC T) hG W i (reduceCover (SequenceAverages.N0 T) x) =
        Ad (w (reduceCover (SequenceAverages.N0 T) x))
          (current (aC S) hG U i (reduceCover (SequenceAverages.N0 S) x)) := by
  intro V W
  have hTransfer := critical_regular_auxiliary_readings hG S T hL hk U P hInjective
  let W₀ := coverFieldOnTorus (SequenceAverages.N0 T) P V
  refine ⟨?_, ?_⟩
  · intro i x hx hx'
    unfold Config.gauge
    rw [show W i (reduceCover (SequenceAverages.N0 T) x) = _ from
      gaugedCoverExtension_inside P V w hInjective i hx hx', reduceCover_step]
    group
    rfl
  · intro i x hSix
    have hAgree : Six (BondsAgree W (W₀.gauge w)) i (reduceCover (SequenceAverages.N0 T) x) := by
      intro ν hν
      refine ⟨gaugedCoverExtension_bondsAgree P V w ν i x (hSix ν hν).1, ?_⟩
      rw [← reduceCover_unit, ← reduceCover_sub]
      exact gaugedCoverExtension_bondsAgree P V w ν i (x - coverUnit ν) (hSix ν hν).2
    rw [current_local (aC T) hG W (W₀.gauge w) i _ hAgree,
      gauge_current_covariance hG hComplex (aC T) W₀ w hw]
    exact congrArg (Ad (w (reduceCover (SequenceAverages.N0 T) x))) (hTransfer.2 i x hSix)

/-- A finite set of fine lifts covers every auxiliary interior bond.
Its averaging collar and the current stencils of those lifts stay
inside the embedded rectangle. -/
theorem critical_regular_auxiliary_support (T : SeqDom) (t : ℕ) (B : CoverGridBox)
    (width margin : ℕ) (hClear : (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)))
    (hRoom : ∀ (x y : Site (SequenceAverages.N0 T)), T.ef x ∈ T.Ω 1 →
      (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = y) :
    ∃ (P : Finset CoverSite) (Q : Set (Site (SequenceAverages.N0 T))),
      Set.InjOn (reduceCover (SequenceAverages.N0 T)) (↑P : Set CoverSite) ∧
      (↑P : Set CoverSite) ⊆ B.fineSites width margin ∧
      (∀ i x, (i, x) ∈ supportInteriorBonds T →
        x ∈ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite)) ∧
      (∀ x ∈ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite), ∀ y,
        Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q) ∧
      (∀ i x, x ∈ Q →
        ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = x ∧
          z + coverUnit i ∈ B.fineSites width margin) ∧
      ∀ i z, z ∈ P → ∀ ν, ν ≠ i →
        CoverPlaqIn (B.fineSites width margin) ν i z ∧
          CoverPlaqIn (B.fineSites width margin) ν i (z - coverUnit ν) := by
  classical
  let n := SequenceAverages.N0 T
  let D := B.fineSites width margin
  let Near (x : Site n) := ∃ y : Site n, T.ef y ∈ T.Ω 1 ∧ Blocks.dinf x y ≤ 1
  let K := {z ∈ D | Near (reduceCover n z)}
  let Q : Set (Site n) := {x | ∃ y : Site n, T.ef y ∈ T.Ω 1 ∧ Blocks.dinf x y ≤ 2 * T.L ^ t + 1}
  have hKD : K ⊆ D := fun _ hx => hx.1
  have hD : Set.InjOn (reduceCover n) D :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  have hK : K.Finite := (Set.toFinite ((reduceCover n) '' K)).of_finite_image (hD.mono hKD)
  let P := hK.toFinset
  have hPK : ∀ z, z ∈ P ↔ z ∈ K := fun z => Set.Finite.mem_toFinset hK
  have hNearQ (x : Site n) (hx : Near x) : x ∈ Q := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy, hxy.trans (Nat.le_add_left _ _)⟩
  have hLiftQ (x : Site n) (hx : x ∈ Q) : ∃ z ∈ D, reduceCover n z = x := by
    obtain ⟨y, hy, hxy⟩ := hx
    have hCast : (Blocks.dinf x y : ℝ) ≤ (2 * (T.L : ℝ)^t + 1) := by exact_mod_cast hxy
    exact hRoom y x hy (hCast.trans (by linarith only [hClear]))
  have hNearLift (x : Site n) (hx : x ∈ Q) (x' : Site n) (hxx' : Blocks.dinf x' x ≤ 1) :
      ∃ z ∈ D, reduceCover n z = x' := by
    obtain ⟨y, hy, hxy⟩ := hx
    have hDist := (Blocks.dinf_triangle x' x y).trans (Nat.add_le_add hxx' hxy)
    have hBound : Blocks.dinf x' y ≤ 2 * T.L ^ t + 2 := by omega
    have hCast : (Blocks.dinf x' y : ℝ) ≤ 2 * (T.L : ℝ)^t + 2 := by exact_mod_cast hBound
    exact hRoom y x' hy (hCast.trans hClear)
  have hInterior (i : Fin 4) (x : Site n) (hx : (i, x) ∈ supportInteriorBonds T) : Near x := by
    change x ∈ T.toDomSeq.Ω 1 ∨ x + unit n i ∈ T.toDomSeq.Ω 1 at hx
    rcases hx with hx | hx
    · exact ⟨x, T.mem_toDomSeq_Ω.mp hx, by simp [Blocks.dinf, Blocks.cd]⟩
    · refine ⟨x + unit n i, T.mem_toDomSeq_Ω.mp hx, ?_⟩
      rw [Blocks.dinf_comm]
      exact dinf_add_unit x i
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hD.mono (fun z hz => (hPK z).mp hz |>.1)
  · exact fun z hz => ((hPK z).mp hz).1
  · intro i x hx
    have h := hInterior i x hx
    obtain ⟨z, hz, rfl⟩ := hLiftQ x (hNearQ x h)
    exact ⟨z, (hPK z).mpr ⟨hz, h⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ y hy
    obtain ⟨x, hx, hzx⟩ := ((hPK z).mp hz).2
    exact ⟨x, hx, (Blocks.dinf_triangle y (reduceCover n z) x).trans (Nat.add_le_add hy hzx)⟩
  · intro i x hx
    obtain ⟨z, hz, rfl⟩ := hLiftQ x hx
    refine ⟨z, hz, rfl, B.cover_neighbour_inside width margin n hInj z hz (hNearLift _ hx) _ ?_⟩
    intro ν
    by_cases hi : ν = i <;> simp [coverUnit, Pi.single_apply, hi]
  · intro i z hz ν hν
    have h := (hPK z).mp hz
    exact coverPlaquettes_of_neighbourhood z
      (B.cover_neighbour_inside width margin n hInj z h.1 (hNearLift _ (hNearQ _ h.2))) ν i hν

end

end CoreLean.RetainedVariational
