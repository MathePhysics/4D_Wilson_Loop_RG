module

public import CoreLean.RetainedCriticalRegularCube
public import CoreLean.RetainedSupportGeometry

@[expose] public section

/-! The pushforward of a finitely supported covering variation and its
pairing with the periodically lifted current. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge ConcretePairing PairConcrete
  SequenceIndex MultiscaleAverages RelativeAverage RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => fun g : Matˣ => LogM (g : Mat)

/-- A torus bond receives the sum of the variation over its lifts. -/
def criticalRegularPushForm (n : ℕ) (P : Finset CoverSite) (A : Fin 4 → CoverSite → Mat) :
    Form1 N n := by
  classical
  exact fun i x => ∑ y ∈ P.filter (fun z => reduceCover n z = x), A i y

/-- The pushforward and pullback are paired with the same fine-spacing
weight even when different points of the covering support coincide. -/
theorem critical_regular_push_pairing {n : ℕ} [NeZero n] (a : ℂ)
    (P : Finset CoverSite) (A : Fin 4 → CoverSite → Mat) (J : Form1 N n) :
    pairForm1 a (criticalRegularPushForm n P A) J =
      ∑ i : Fin 4, ∑ y ∈ P, a ^ 4 * ntr (A i y * J i (reduceCover n y)) := by
  classical
  rw [pairForm1_apply]
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := fun y => a ^ 4 * ntr (A i y * J i (reduceCover n y))
  calc
    _ = ∑ x : Site n, ∑ y ∈ P.filter (fun z => reduceCover n z = x), f y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [criticalRegularPushForm, Finset.sum_mul, ntr_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      change a ^ 4 * ntr (A i y * J i x) = a ^ 4 * ntr (A i y * J i (reduceCover n y))
      rw [(Finset.mem_filter.mp hy).2]
    _ = ∑ y ∈ P, f y := Finset.sum_fiberwise P (reduceCover n) f

/-- On an embedded finite support the covering variation recovers the
auxiliary torus form. -/
theorem critical_regular_push_pull {n : ℕ} (P : Finset CoverSite) (B : Form1 N n)
    (hInj : Set.InjOn (reduceCover n) (↑P : Set CoverSite))
    (hSupp : ∀ i x, x ∉ (reduceCover n) '' (↑P : Set CoverSite) → B i x = 0) :
    criticalRegularPushForm n P (fun i y => B i (reduceCover n y)) = B := by
  classical
  funext i x
  unfold criticalRegularPushForm
  by_cases hx : x ∈ (reduceCover n) '' (↑P : Set CoverSite)
  · obtain ⟨y, hy, rfl⟩ := hx
    refine Finset.sum_eq_single_of_mem y (Finset.mem_filter.mpr ⟨hy, rfl⟩) ?_
    intro z hz hzy
    have h := Finset.mem_filter.mp hz
    exact (hzy (hInj h.1 hy h.2)).elim
  · rw [hSupp i x hx]
    exact Finset.sum_eq_zero fun y hy => (hx ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩).elim

/-- Undoing the gauge on the supported variation transfers the
auxiliary current pairing to the original sequence. -/
theorem critical_regular_transfer_current_pairing [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (S T : SeqDom) (ha : a0 T = a0 S) (P : Finset CoverSite)
    (U : Config N (SequenceAverages.N0 S)) (W : Config N (SequenceAverages.N0 T))
    (u : CoverSite → Matˣ) (B : Form1 N (SequenceAverages.N0 T))
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (↑P : Set CoverSite))
    (hSupp : ∀ i x, x ∉ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite) → B i x = 0)
    (hCurrent : ∀ i y, y ∈ P →
      current (aC T) hG W i (reduceCover (SequenceAverages.N0 T) y) =
        Ad (u y) (current (aC S) hG U i (reduceCover (SequenceAverages.N0 S) y))) :
    let A := criticalRegularPushForm (SequenceAverages.N0 S) P
      (fun i y => Ad (u y)⁻¹ (B i (reduceCover (SequenceAverages.N0 T) y)))
    pairForm1 (aC T) B (current (aC T) hG W) = pairForm1 (aC S) A (current (aC S) hG U) := by
  intro A
  have hSpace : aC T = aC S := congrArg Complex.ofReal ha
  let JT := current (aC T) hG W
  let JS := current (aC S) hG U
  have hBT := critical_regular_push_pull P B hInj hSupp
  change pairForm1 (aC T) B JT = pairForm1 (aC S) A JS
  rw [← hBT, critical_regular_push_pairing]
  unfold A
  rw [critical_regular_push_pairing, hSpace]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y hy => ?_
  have hp := hCurrent i y hy
  change JT i (reduceCover (SequenceAverages.N0 T) y) =
    Ad (u y) (JS i (reduceCover (SequenceAverages.N0 S) y)) at hp
  rw [hp, ntr_Ad_mul, inv_inv]

/-- A transfer of the averaging kernel gives criticality on the
auxiliary sequence. Exterior fine rows supply the required support. -/
theorem critical_regular_auxiliary_critical_of_kernel [NeZero N] {G : GaugeGroup N}
    (hGc : IsClosed G.mats) (hG : G.LieInput) (S T : SeqDom)
    (ha : a0 T = a0 S) (P : Finset CoverSite) (u : CoverSite → Matˣ)
    (U : Config N (SequenceAverages.N0 S)) (W : Config N (SequenceAverages.N0 T))
    (hU : CriticalField S hG U) (hu : ∀ y ∈ P, u y ∈ G.carrier)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (↑P : Set CoverSite))
    (hRoom : ∀ i x, (i, x) ∈ supportInteriorBonds T →
      x ∈ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite))
    (hCurrent : ∀ i y, y ∈ P →
      current (aC T) hG W i (reduceCover (SequenceAverages.N0 T) y) =
        Ad (u y) (current (aC S) hG U i (reduceCover (SequenceAverages.N0 S) y)))
    (hKernel : ∀ B : Form1 N (SequenceAverages.N0 T),
      Qseq T (fun _ => True) (fun g : Matˣ => LogM (g : Mat)) W B = 0 →
      Qseq S (fun _ => True) (fun g : Matˣ => LogM (g : Mat)) U
        (criticalRegularPushForm (SequenceAverages.N0 S) P
          (fun i y => Ad (u y)⁻¹ (B i (reduceCover (SequenceAverages.N0 T) y)))) = 0) :
    CriticalField T hG W := by
  classical
  intro B hB hQ
  let A := criticalRegularPushForm (SequenceAverages.N0 S) P
    (fun i y => Ad (u y)⁻¹ (B i (reduceCover (SequenceAverages.N0 T) y)))
  have hLie (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : A i x ∈ G.lie := by
    change (∑ y ∈ P.filter (fun y => reduceCover (SequenceAverages.N0 S) y = x),
      Ad (u y)⁻¹ (B i (reduceCover (SequenceAverages.N0 T) y))) ∈ G.lie
    refine RelativeAverage.sum_mem_lie G hGc _ _ fun y hy => ?_
    exact GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu y (Finset.mem_filter.mp hy).1)) (hB i _)
  have hSupp (i : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : x ∉ (reduceCover (SequenceAverages.N0 T)) '' (↑P : Set CoverSite)) : B i x = 0 := by
    have he : (i, x) ∉ supportInteriorBonds T := fun h => hx (hRoom i x h)
    have h := congrFun hQ (supportZeroBond T i x he)
    rw [support_Qseq_exterior T W B i x he, Pi.zero_apply] at h
    exact h
  exact (critical_regular_transfer_current_pairing hG S T ha P U W u B hInj hSupp hCurrent).trans
    (hU A hLie (hKernel B hQ))

/-- A kernel variation continues to vanish after averaging on any
two-block bond whose endpoints stay outside the next domain. The
non-retained rows follow from locality and the preceding-level rows. -/
theorem critical_regular_kernel_away_from_next_domain (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S))
    (hKer : Qseq S (fun _ => True) logUnit U B = 0) :
    ∀ j ≤ S.k, ∀ (i : Fin 4) (x : Level[S, j]),
      levelPoint S j x ∉ S.Ω (j + 1) → levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1) →
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B i x = 0 := by
  classical
  have hRow (j : ℕ) (i : Fin 4) (x : Level[S, j])
      (hc : SequenceIndex.IsLayerBond S (j, levelPoint S j x, i)) :
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B i x = 0 := by
    let c : LBond S := ⟨_, hc⟩
    have h := congrFun hKer c
    change Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B i
      (crd S j (levelPoint S j x)) = 0 at h
    rwa [levelCoordinates S hc.1 x] at h
  have hLayer (j : ℕ) (hj : j ≤ S.k) (i : Fin 4) (x : Level[S, j])
      (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j)
      (hx : levelPoint S j x ∉ S.Ω (j + 1)) (hx' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1)) :
      SequenceIndex.IsLayerBond S (j, levelPoint S j x, i) := by
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hj]
    exact ⟨hj, levelPoint_mem_lattice S hj x, hIn, hx, hx'⟩
  intro j
  induction j with
  | zero =>
    intro hj i x hx hx'
    exact hRow 0 i x (hLayer 0 hj i x (Or.inl (by rw [S.Ω_zero]; trivial)) hx hx')
  | succ j ih =>
    intro hj i x hx hx'
    by_cases hIn : levelPoint S (j + 1) x ∈ S.Ω (j + 1) ∨
        levelPoint S (j + 1) (x + unit _ i) ∈ S.Ω (j + 1)
    · exact hRow _ i x (hLayer _ hj i x hIn hx hx')
    have hn : j < S.k := hj
    let z := up (hS S) S.mT S.k j x
    have hSize := RetainedInteriorAveragesStep.level_size S hn
    have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := by omega
    have hParent (w : Level[S, j + 1]) (p : Level[S, j])
        (hp : AxialReference.Bm (up (hS S) S.mT S.k j w) (hS S) p) :
        RetainedInteriorParentChain.parent S j p = w := by
      rw [← StraightExtension.ofs_rep (up (hS S) S.mT S.k j w) (hS S) p]
      exact parent_of_child S hn w _ hp
    have hOff (p : Level[S, j]) (hp : InBoxB z (hS S) i p) :
        levelPoint S j p ∉ S.Ω (j + 1) := by
      have hMem := RetainedInteriorParentChain.parent_mem_Ω_iff S hn p
      rcases hp with hp | hp
      · rw [hParent x p hp] at hMem
        exact fun ht => (not_or.mp hIn).1 (hMem.mpr ht)
      · rw [hParent (x + unit _ i) p (bp_is_next_bm S hn hRoom x i p hp)] at hMem
        exact fun ht => (not_or.mp hIn).2 (hMem.mpr ht)
    let D := Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j B
    have hRestrict : restrictF D (InBoxB z (hS S) i) = 0 := by
      classical
      funext ν p
      by_cases hp : InBoxB z (hS S) i p ∧ InBoxB z (hS S) i (p + unit _ ν)
      · have h := ih hn.le ν p (hOff p hp.1) (hOff _ hp.2)
        simpa only [restrictF, ite_eq_left hp, Pi.zero_apply, D] using h
      · simp only [restrictF, ite_eq_right hp, Pi.zero_apply]
    change Qlin (averaged S U j) z i (hS S) D = 0
    rw [LocalLevels.Qlin_restrict hRoom, hRestrict, map_zero]

end

end CoreLean.RetainedVariational
