module

public import CoreLean.CoverZone

@[expose] public section

/-! # The pull-back of a regular critical configuration

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The lifted minimisers": "its plaquettes and
its currents are those of `U_j(e^{iB})` at the images, so that it lies in the set `𝔘(a^v_0)` of `𝕋'` with `U_j(e^{iB})`
in that of `𝕋`. It is critical: for a `1`-form `δA'` on `𝕋'` with `Q(U_j(e^{iB}) ∘ p)δA' = 0` the form `δA` on `𝕋` whose
value at a bond is the sum of the values of `δA'` at its preimages satisfies `Q(U_j(e^{iB}))δA = 0`, the relative
averages being linear and local, and `⟨δA', J(U_j(e^{iB}) ∘ p)⟩ = ⟨δA, J(U_j(e^{iB}))⟩ = 0`, the current of the lift
being the lift of the current".

* `regular_pullC`: the regularity class of the sequence of the polarisation, all of whose domains up to `j` are the
  torus, is preserved (`plaq_pullC`, `current_pullC`).
* `critical_pullC`: the push-forward `δA` of a real form is real (`push_mem_lie`), its relative averages are the
  push-forwards of those of `δA'` (`critical_regular_averaging_periodic_push`), so they vanish at the bonds of the
  layer, every one of which is a bond `⟨y, y + e_κ⟩` of the level `j` (`eq_zoneBond`); and the pairing with the
  pulled-back current is the pairing of the push-forward (`pair1_pull`).
* `push_mem_lie`, `regular_pullC`, `critical_pullC`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "logUnit" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
lemma push_mem_lie (hGc : IsClosed G.mats) {n n' : ℕ} [NeZero n'] (hd : n ∣ n') {A' : Form1 N n'}
    (hA' : ∀ μ x, A' μ x ∈ G.lie) (μ : Fin 4) (x : Site n) : criticalRegularPeriodPush hd A' μ x ∈ G.lie := by
  classical
  unfold criticalRegularPeriodPush
  induction (Finset.univ.filter fun y => criticalRegularPeriodReduction hd y = x) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact G.zero_mem_lie
  | insert y s hy ih => rw [Finset.sum_insert hy]; exact GaugeGroup.add_mem_lie hGc (hA' μ y) ih

variable {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
  (hj : j ≤ S.k) (hj' : j ≤ S'.k)

/-- **The pull-back of a regular configuration is regular.** -/
theorem regular_pullC (hc : IsCover S S' d) {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hU : RegularField (zoneT S Q univ j hj) hG U α) :
    RegularField (zoneT S' Q' univ j hj') hG (pullC (coverDvd hc 0) U) α := by
  obtain ⟨L', h1, h2, k', mT', h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩ := S'
  obtain ⟨hL, hk, hmM, hmT⟩ := hc
  simp only at hL hk hmT
  subst hL hk hmT
  obtain ⟨hUG, hUb⟩ := hU
  refine ⟨fun μ x => hUG μ _, fun i hi => ?_⟩
  by_cases hij : i ≤ j
  · have hΩ := zone_Ω_le S Q hj i hij
    have hΩ' := zone_Ω_le _ Q' hj' i hij
    refine ⟨fun μ ν x hne _ => ?_, fun μ x _ _ => ?_⟩
    · erw [plaq_pullC]
      refine (hUb i hi).1 μ ν _ hne ?_
      rw [hΩ]
      exact ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
    · erw [current_pullC]
      exact (hUb i hi).2 μ _ (by rw [hΩ]; trivial) (by rw [hΩ]; trivial)
  · have hΩ' := zone_Ω_gt _ Q' hj' i (not_le.1 hij)
    refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
    · have h := hP.1; rw [hΩ'] at h; exact absurd h (Set.notMem_empty _)
    · rw [hΩ'] at hx; exact absurd hx (Set.notMem_empty _)

/-- **The pull-back of a critical configuration is critical.** -/
theorem critical_pullC (hGc : IsClosed G.mats) (hc : IsCover S S' d) {U : Config N (SequenceAverages.N0 S)}
    (hU : CriticalField (zoneT S Q univ j hj) hG U) :
    CriticalField (zoneT S' Q' univ j hj') hG (pullC (coverDvd hc 0) U) := by
  classical
  obtain ⟨L', h1, h2, k', mT', h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩ := S'
  obtain ⟨hL, hk, hmM, hmT⟩ := hc
  simp only at hL hk hmT
  subst hL hk hmT
  intro A' hA' hQ'
  set hd0 := coverDvd (S := S) (S' := ⟨S.L, h1, h2, S.k, S.mT + d, h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩)
    ⟨rfl, rfl, hmM, rfl⟩ 0
  have hA := push_mem_lie hGc hd0 hA'
  have hQ : Qseq (zoneT S Q univ j hj) (fun _ => True) logUnit U (criticalRegularPeriodPush hd0 A') = 0 := by
    funext c
    obtain ⟨y, κ, rfl⟩ : ∃ y κ, c = zoneBond S Q hj y κ := ⟨_, _, eq_zoneBond S Q hj c⟩
    show Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j (criticalRegularPeriodPush hd0 A') κ
      (crd S j (levelPoint S j y)) = 0
    rw [RetainedInteriorStraddling.levelCoordinates S hj]
    erw [critical_regular_averaging_periodic_push (hS S) (Nat.le_add_right S.mT d) S.k U A' j hj]
    unfold criticalRegularPeriodPush
    refine Finset.sum_eq_zero fun y' _ => ?_
    have h := congrFun hQ' (zoneBond _ Q' hj' y' κ)
    erw [Qseq_apply] at h
    have e : crd (zoneT _ Q' univ j hj') j (levelPoint _ j y') = y' :=
      RetainedInteriorStraddling.levelCoordinates _ hj' y'
    exact (congrArg _ e).symm.trans h
  have h0 := hU _ hA hQ
  show pairForm1 (aC _) A' (current (aC _) hG (pullC hd0 U)) = 0
  erw [current_pullC, pairForm1_apply, pair1_pull, ← pairForm1_apply]
  exact h0

end Cover
end CoreLean

end
