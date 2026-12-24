module

public import CoreLean.RetainedCriticalRegularAverages
public import CoreLean.RetainedVariationalAveraging

@[expose] public section

/-! Pushforward of the auxiliary averaging kernel to the original torus. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  LatticePaths RetainedInteriorStraddling SFBounds BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => fun g : Matˣ => LogM (g : Mat)

theorem critical_regular_sequence_period_dvd (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (j : ℕ) :
    nn (hS S) S.mT S.k j ∣ nn (hS T) T.mT T.k j := by
  unfold hS
  rw [← hL, ← hk]
  exact critical_regular_period_dvd _ hm _ _

abbrev criticalRegularSequenceReduction (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (j : ℕ) :
    Level[T, j] → Level[S, j] :=
  criticalRegularPeriodReduction (critical_regular_sequence_period_dvd S T hL hk hm j)

theorem critical_regular_sequence_reduction_unit (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (j : ℕ) (x : Level[T, j]) (i : Fin 4) :
    criticalRegularSequenceReduction S T hL hk hm j (x + unit _ i) =
      criticalRegularSequenceReduction S T hL hk hm j x + unit _ i := by
  funext ν
  simp only [criticalRegularSequenceReduction, criticalRegularPeriodReduction, Pi.add_apply, map_add]
  congr 1
  by_cases h : ν = i
  · subst ν
    simp only [unit, Pi.single_eq_same, map_one]
  · simp only [unit, Pi.single_eq_of_ne h, map_zero]

private theorem critical_regular_periodReduction_ups (h : ℕ) {m m' : ℕ} (hm : m ≤ m')
    (k : ℕ) :
    ∀ j ≤ k, ∀ x : Site (nn h m' k j),
      criticalRegularPeriodReduction (critical_regular_period_dvd h hm k 0) (SFCov.ups h m' k j x) =
        SFCov.ups h m k j (criticalRegularPeriodReduction (critical_regular_period_dvd h hm k j) x) := by
  intro j
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro hj x
    rw [SFCov.ups, SFCov.ups, ih (Nat.le_of_succ_le hj), critical_regular_periodReduction_up h hm k j hj]

theorem critical_regular_sequence_reduction_ups (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (j : ℕ) (hj : j ≤ T.k) (x : Level[T, j]) :
    criticalRegularSequenceReduction S T hL hk hm 0 (SFCov.ups (hS T) T.mT T.k j x) =
      SFCov.ups (hS S) S.mT S.k j (criticalRegularSequenceReduction S T hL hk hm j x) := by
  cases S
  cases T
  simp only at hL hk
  subst_vars
  exact critical_regular_periodReduction_ups _ hm _ j hj x

/-- The containment needed for the auxiliary averaging kernel can be
checked just on fine sites of the first positive and terminal domains. -/
theorem critical_regular_observation_domain_containment (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ T.k) (hEmpty : ∀ n, t < n → T.Ω n = ∅)
    (hFirst : ∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ T.Ω 1 →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω (t - 1))
    (hTerminal : ∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ T.Ω t →
      S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t) :
    ∀ j ≤ t, ∀ z : Level[T, j], levelPoint T j z ∈ T.Ω (j + 1) →
      levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j z) ∈ S.Ω (j + 1) := by
  intro j hj z hz
  have hjT := hj.trans htk
  have hjS : j ≤ S.k := hjT.trans_eq hk.symm
  let x := SFCov.ups (hS T) T.mT T.k j z
  let z' := criticalRegularSequenceReduction S T hL hk hm j z
  have hT : T.ef x = levelPoint T j z := by
    change T.ef (SFCov.ups (hS T) T.mT T.k j z) = _
    rw [fineAtLevel T hjT, ef_crd0 T (T_zero_of_mem T (levelPoint_mem_lattice T hjT z))]
  have hS : S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) = levelPoint S j z' := by
    change S.ef (criticalRegularSequenceReduction S T hL hk hm 0 (SFCov.ups (hS T) T.mT T.k j z)) = _
    rw [critical_regular_sequence_reduction_ups S T hL hk hm j hjT, fineAtLevel S hjS,
      ef_crd0 S (T_zero_of_mem S (levelPoint_mem_lattice S hjS z'))]
  by_cases hSame : j + 1 = t
  · exact hSame.symm ▸ (hS ▸ hTerminal x (hT.symm ▸ (hSame ▸ hz)))
  by_cases hBefore : j + 1 < t
  · have hIn : T.ef x ∈ T.Ω 1 := hT.symm ▸ T.Ω_anti (by omega : 1 ≤ j + 1) hz
    exact S.Ω_anti (by omega : j + 1 ≤ t - 1) (hS ▸ hFirst x hIn)
  exact (Set.notMem_empty _ (hEmpty (j + 1) (by omega) ▸ hz)).elim

private theorem critical_regular_sequence_push (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S]) (A : Form[T]) :
    let d := critical_regular_sequence_period_dvd S T hL hk hm
    let V : Cfg[T] := fun i x => U i (criticalRegularSequenceReduction S T hL hk hm 0 x)
    let A' := criticalRegularPeriodPush (d 0) A
    ∀ j ≤ S.k, Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j A' =
      criticalRegularPeriodPush (d j) (Qcomp (hS T) T.mT T.k (fun _ => True) logUnit V j A) := by
  cases S
  cases T
  simp only at hL hk
  subst_vars
  exact critical_regular_averaging_periodic_push _ hm _ U A

/-- The canonical averaged links of the periodic continuation read
the original averaged links on every active level. -/
theorem critical_regular_sequence_averages_pullback (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S])
    (j : ℕ) (hj : j ≤ T.k) (i : Fin 4) (x : Level[T, j]) :
    averaged T (fun i x => U i (criticalRegularSequenceReduction S T hL hk hm 0 x)) j i x =
      averaged S U j i (criticalRegularSequenceReduction S T hL hk hm j x) := by
  cases S
  cases T
  simp only at hL hk
  subst_vars
  exact ((critical_regular_averaging_periodic_pullback _ hm _ U 0 j hj i x).1).symm

theorem critical_regular_sequence_reduction_up (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (j : ℕ)
    (hj : j < T.k) (x : Level[T, j + 1]) :
    criticalRegularSequenceReduction S T hL hk hm j (up (hS T) T.mT T.k j x) =
      up (hS S) S.mT S.k j (criticalRegularSequenceReduction S T hL hk hm (j + 1) x) := by
  cases S
  cases T
  simp only at hL hk
  subst_vars
  exact critical_regular_periodReduction_up _ hm _ j hj x

/-- The pushed variation lies in the original kernel if the observation
domains project inside the original domains and its averaging boxes fit
in the region where the auxiliary field matches the periodic pullback. -/
theorem critical_regular_transfer_kernel [NeZero N] (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (W : Cfg[T]) (A : Form[T]) (t : ℕ) (ht : t ≤ T.k)
    (hEmpty : T.Ω (t + 1) = ∅)
    (hDomains : ∀ j ≤ t, ∀ z : Level[T, j], levelPoint T j z ∈ T.Ω (j + 1) →
      levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j z) ∈ S.Ω (j + 1))
    (P Q : Set (Site (SequenceAverages.N0 T)))
    (hCollar : ∀ x ∈ P, ∀ y, Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q)
    (hU : ∀ i x, x ∈ Q → x + unit _ i ∈ Q →
      W i x = U i (criticalRegularSequenceReduction S T hL hk hm 0 x))
    (hSupp : ∀ i x, x ∉ P → A i x = 0)
    (hKernel : Qseq T (fun _ => True) logUnit W A = 0) :
    Qseq S (fun _ => True) logUnit U
      (criticalRegularPeriodPush (critical_regular_sequence_period_dvd S T hL hk hm 0) A) = 0 := by
  let d := critical_regular_sequence_period_dvd S T hL hk hm
  let red := criticalRegularSequenceReduction S T hL hk hm
  let V : Cfg[T] := fun i x => U i (red 0 x)
  let A' := criticalRegularPeriodPush (d 0) A
  let qs := fun j => Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j A'
  let qt := fun j => Qcomp (hS T) T.mT T.k (fun _ => True) logUnit W j A
  have hSmall (j : ℕ) (hj : j ≤ t) : qs j = criticalRegularPeriodPush (d j) (qt j) := by
    have hjk : j ≤ S.k := hj.trans (hk.symm ▸ ht)
    have h := critical_regular_sequence_push S T hL hk hm U A j hjk
    have hLocal := critical_regular_averaging_same_on_collar T W V A P Q ht hCollar hU hSupp j hj
    change qs j = criticalRegularPeriodPush (d j)
      (Qcomp (hS T) T.mT T.k (fun _ => True) logUnit V j A) at h
    rw [← hLocal] at h
    exact h
  have hZero (j : ℕ) (hj : j ≤ t) (i : Fin 4) (x : Level[S, j])
      (hx : levelPoint S j x ∉ S.Ω (j + 1)) (hx' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1)) :
      qs j i x = 0 := by
    classical
    rw [hSmall j hj]
    change (∑ y ∈ Finset.univ.filter (fun y => red j y = x), qt j i y) = 0
    refine Finset.sum_eq_zero fun y hy => ?_
    have hRed : red j y = x := (Finset.mem_filter.mp hy).2
    have hy₀ : levelPoint T j y ∉ T.Ω (j + 1) := by
      intro h
      exact hx (hRed ▸ hDomains j hj y h)
    have hy₁ : levelPoint T j (y + unit _ i) ∉ T.Ω (j + 1) := by
      intro h
      have hRed' := (critical_regular_sequence_reduction_unit S T hL hk hm j y i).trans
        (congrArg (fun r => r + unit _ i) hRed)
      exact hx' (hRed' ▸ hDomains j hj (y + unit _ i) h)
    exact critical_regular_kernel_away_from_next_domain T W A hKernel j (hj.trans ht) i y hy₀ hy₁
  have hTop : qs t = 0 := by
    rw [hSmall t le_rfl]
    funext i x
    classical
    change (∑ y ∈ Finset.univ.filter (fun y => red t y = x), qt t i y) = 0
    refine Finset.sum_eq_zero fun y _ => ?_
    exact critical_regular_kernel_away_from_next_domain T W A hKernel t ht i y
      (hEmpty ▸ Set.notMem_empty _) (hEmpty ▸ Set.notMem_empty _)
  have hHigher (j : ℕ) (hj : t ≤ j) : qs j = 0 := by
    induction j with
    | zero => exact (by omega : t = 0) ▸ hTop
    | succ j ih =>
      by_cases he : t = j + 1
      · exact he ▸ hTop
      change Qstep (hS S) S.mT S.k j (Mpow (hS S) S.mT S.k (fun _ => True) logUnit U j) (qs j) = 0
      rw [ih (by omega), map_zero]
  funext c
  have hc : c.val.2.1 ∈ S.TL c.scale := c.property.2.1
  have hj := c.property.1
  let x := crd S c.scale c.val.2.1
  let i := c.val.2.2
  change qs c.scale i x = 0
  by_cases ht' : c.scale ≤ t
  · have hOrigin : levelPoint S c.scale x = c.val.2.1 := levelPoint_crd S hj hc
    have hTarget : levelPoint S c.scale (x + unit _ i) = c.val.2.1 + step S c.scale i := by
      rw [levelPoint_step S (j := c.scale) hj, hOrigin]
    exact hZero c.scale ht' i x (hOrigin.symm ▸ c.property.2.2.2.1)
      (hTarget.symm ▸ c.property.2.2.2.2)
  rw [hHigher c.scale (by omega), Pi.zero_apply, Pi.zero_apply]

/-- The auxiliary gauge field is critical whenever the chosen box
contains the support collar, the continued field agrees there, and the
auxiliary domains project inside the original domains. -/
theorem critical_regular_auxiliary_critical [NeZero N] {G : GaugeGroup N}
    (hGc : IsClosed G.mats) (hG : G.LieInput) (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (W : Cfg[T]) (hCrit : CriticalField S hG U)
    (t : ℕ) (ht : t ≤ T.k) (hEmpty : T.Ω (t + 1) = ∅)
    (hDomains : ∀ j ≤ t, ∀ z : Level[T, j], levelPoint T j z ∈ T.Ω (j + 1) →
      levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j z) ∈ S.Ω (j + 1))
    (P : Finset CoverSite) (Q : Set (Site (SequenceAverages.N0 T)))
    (w : Site (SequenceAverages.N0 T) → Matˣ) (hw : ∀ x, w x ∈ G.carrier)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (↑P : Set CoverSite))
    (hRoom : ∀ i x, (i, x) ∈ supportInteriorBonds T →
      x ∈ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite))
    (hCollar : ∀ x ∈ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite), ∀ y,
      Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q)
    (hAgree : ∀ i x, x ∈ Q → x + unit _ i ∈ Q →
      (W.gauge (fun x => (w x)⁻¹)) i x = U i (criticalRegularSequenceReduction S T hL hk hm 0 x))
    (hCurrent : ∀ i y, y ∈ P →
      current (PairConcrete.aC T) hG W i (reduceCover (SequenceAverages.N0 T) y) =
        Ad (w (reduceCover (SequenceAverages.N0 T) y))
          (current (PairConcrete.aC S) hG U i (reduceCover (SequenceAverages.N0 S) y)))
    (hRows : ∀ c : LBond T, SFCov.QGood1 (hS T) T.mT T.k W c.scale c.val.2.2
      (crd T c.scale c.val.2.1)) :
    CriticalField T hG W := by
  let wInv := fun x => (w x)⁻¹
  let W₀ := W.gauge wInv
  have ha : a0 T = a0 S := congrArg₂ eta hL.symm hk.symm
  refine critical_regular_auxiliary_critical_of_kernel hGc hG S T ha P
    (fun y => w (reduceCover (SequenceAverages.N0 T) y)) U W hCrit (fun y _ => hw _) hInj hRoom hCurrent ?_
  intro B hQ
  let B₀ := AdF1 wInv B
  have hB₀ : Qseq T (fun _ => True) logUnit W₀ B₀ = 0 := by
    funext c
    have h := SFCov.Qseq_gauge_loc_active T W wInv
      (fun x X => by
        dsimp only [wInv]
        rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hw x))]
        linarith only [norm_nonneg X])
      (fun _ hl => RetainedInteriorAveragesStep.level_size T hl) hRows B c
    change Qseq T (fun _ => True) logUnit W₀ B₀ c =
      Ad (SFCov.uC T wInv c) (Qseq T (fun _ => True) logUnit W B c) at h
    rw [hQ, Pi.zero_apply, BlockAverageTransports.Ad_zero] at h
    exact h
  have hSupport (i : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : x ∉ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite)) : B₀ i x = 0 := by
    have he : (i, x) ∉ supportInteriorBonds T := fun h => hx (hRoom i x h)
    have h := congrFun hB₀ (supportZeroBond T i x he)
    rw [support_Qseq_exterior T W₀ B₀ i x he, Pi.zero_apply] at h
    exact h
  have h := critical_regular_transfer_kernel S T hL hk hm U W₀ B₀ t ht hEmpty hDomains
    ((reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite)) Q hCollar hAgree hSupport hB₀
  have hPush := critical_regular_cover_push_eq_period_push (critical_regular_sequence_period_dvd S T hL hk hm 0)
    P B₀ hInj hSupport
  change Qseq S (fun _ => True) logUnit U
    (criticalRegularPushForm (SequenceAverages.N0 S) P (fun i y => B₀ i (reduceCover (SequenceAverages.N0 T) y))) = 0
  rwa [hPush]

/-- Criticality of the actual gauged extension on the observation
sequence, from its verified collar and the two domain projections. -/
theorem critical_regular_continued_cube_critical [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (S T : SeqDom), T.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]), CriticalField S hG U → 2 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (t : ℕ), 1 ≤ t → t ≤ T.k → (∀ n, t < n → T.Ω n = ∅) →
      (∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ T.Ω 1 →
        S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω (t - 1)) →
      (∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ T.Ω t →
        S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t) →
    ∀ (B : CoverGridBox) (width margin : ℕ), 2 * (T.L : ℝ)^t + 2 ≤ margin / 2 →
      Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) →
      (∀ (x y : Site (SequenceAverages.N0 T)), T.ef x ∈ T.Ω 1 →
        (Blocks.dinf y x : ℝ) ≤ margin / 2 →
        ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = y) →
    ∀ (w : Site (SequenceAverages.N0 T) → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ δ : ℝ, 0 ≤ δ → (T.L : ℝ)^2 * δ ≤ c →
      let W := gaugedCoverExtension (B.fineSites width margin)
        (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
      RegularField T hG W δ → CriticalField T hG W := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  obtain ⟨c, hc, hCharts⟩ := variationalRowCharts_of_plaquettes G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S T hTL hL hk hm U hCrit hRM t ht htk hEmpty hFirst hTerminal B width margin
    hClear hInj hRoom w hw δ hδ hSmall W hReg
  let D := B.fineSites width margin
  let n := SequenceAverages.N0 T
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hhT : hS T = h := by rw [hS, hTL]
  have hGood := hCharts T hhT hRM W δ hδ hSmall hReg.1 (fun j hj => (hReg.2 j hj).1)
  obtain ⟨P, Q, hInjP, _, hSupport, hCollar, hBond, hSix⟩ :=
    critical_regular_auxiliary_support T t B width margin hClear hInj hRoom
  have hInjD : Set.InjOn (reduceCover n) D :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  have hRead := critical_regular_auxiliary_gauge_readings hG hComplex S T hL.symm hk.symm U D w hw hInjD
  have hDomains := critical_regular_observation_domain_containment S T hL hk hm t ht htk hEmpty hFirst hTerminal
  refine critical_regular_auxiliary_critical hGc hG S T hL hk hm U W hCrit t htk
    (hEmpty (t + 1) (by omega)) hDomains P Q w hw hInjP hSupport hCollar ?_ ?_ hGood
  · intro i x hx _
    obtain ⟨z, hz, rfl, hz'⟩ := hBond i x hx
    exact (hRead.1 i z hz hz').trans (congrArg (U i)
      (critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm 0) z).symm)
  · intro i y hy
    exact hRead.2 i y (hSix i y hy)

end

end CoreLean.RetainedVariational
