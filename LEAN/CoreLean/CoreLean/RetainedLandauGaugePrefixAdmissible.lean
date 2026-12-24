module

public import CoreLean.RetainedAdmissibleIdentity

@[expose] public section

/-! An admissible transformation on one prefix is admissible on the next. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages BlockPaths LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- Averaging a fine transformation uses the same lattice data on every truncation. -/
theorem averagedGauge_truncate (S : SeqDom) (m : ℕ) (t : TransportRule) (U₀ : Cfg[S])
    (u : Level[S,0] → GLN) (j : ℕ) :
    averagedGauge (S.truncate m) t U₀ u j = averagedGauge S t U₀ u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [averagedGauge, ih]
    rfl

private lemma coordinates_levelPoint (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    crd S j (levelPoint S j x) = x := by
  have hinj : Function.Injective (levelPoint S j) := by
    apply Lattices.emb_injective S.Lpos
    simp [nn, ← L_eq]
  exact hinj (levelPoint_crd S hj (levelPoint_mem_lattice S hj x))

/-- At the new determining sites the last average is applied to a block of identity
values from the previous determining set. -/
theorem admissible_truncate_succ (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (t : TransportRule) (U₀ : Cfg[S]) (u : Level[S,0] → GLN)
    (hu : Admissible (S.truncate n) t U₀ u) :
    Admissible (S.truncate (n + 1)) t U₀ u := by
  intro y
  let j := y.val.1
  let p := y.val.2
  have hjk : j ≤ S.k := y.property.1
  have hΓ : p ∈ (S.truncate (n + 1)).Γ j := y.property.2
  have hj : j ≤ n + 1 := by
    by_contra! h
    rw [SeqDom.truncate_layer_of_gt S h] at hΓ
    exact hΓ
  change averagedGauge (S.truncate (n + 1)) t U₀ u j (crd S j p) = 1
  rw [averagedGauge_truncate]
  by_cases hOld : j ≤ n
  · have hΓ_orig : p ∈ S.Γ j := by
      rwa [← SeqDom.truncate_layer_of_lt S (show j < n + 1 by omega)]
    have hΓ_old : p ∈ (S.truncate n).Γ j := by
      rcases lt_or_eq_of_le hOld with hLt | he
      · rwa [SeqDom.truncate_layer_of_lt S hLt]
      · rw [he, SeqDom.truncate_layer_last]
        rw [he] at hΓ_orig
        exact hΓ_orig.1
    let y₀ : BPt (S.truncate n) := ⟨(j, p), hjk, hΓ_old⟩
    have h := hu y₀
    change averagedGauge (S.truncate n) t U₀ u j (crd S j p) = 1 at h
    rwa [averagedGauge_truncate] at h
  have hTop : j = n + 1 := by omega
  rw [hTop, SeqDom.truncate_layer_last] at hΓ
  rw [hTop]
  let y' := crd S (n + 1) p
  let z := up (hS S) S.mT S.k n y'
  have hy' : levelPoint S (n + 1) y' = p := levelPoint_crd S (Nat.succ_le_of_lt hn) hΓ.2
  have hPrev (x : Level[S,n]) (hx : levelPoint S n x ∈ S.Ω n) :
      averagedGauge S t U₀ u n x = 1 := by
    let p₀ := levelPoint S n x
    have hp₀ : p₀ ∈ (S.truncate n).Γ n := by
      rw [SeqDom.truncate_layer_last]
      exact ⟨hx, levelPoint_mem_lattice S hn.le x⟩
    let y₀ : BPt (S.truncate n) := ⟨(n, p₀), hn.le, hp₀⟩
    have h := hu y₀
    change averagedGauge (S.truncate n) t U₀ u n (crd S n p₀) = 1 at h
    rwa [averagedGauge_truncate, coordinates_levelPoint S hn.le x] at h
  have hCentre : averagedGauge S t U₀ u n z = 1 := by
    apply hPrev
    rw [show levelPoint S n z = levelPoint S (n + 1) y' from levelPoint_up S hn y', hy']
    exact S.Ω_anti (Nat.le_succ n) hΓ.1
  have hChild (x : Pts (hS S)) : averagedGauge S t U₀ u n (ofs z (offP (hS S) x)) = 1 := by
    apply hPrev
    apply S.Ω_anti (Nat.le_succ n)
    rw [S.Ω_eq_cells (Nat.succ_le_of_lt hn)]
    apply Set.mem_iUnion₂.2
    refine ⟨p, ⟨hΓ.2, hΓ.1⟩, ?_⟩
    simpa only [hy'] using child_mem_parent_cell S hn y' _ (offP_inM _ x)
  change averagedGauge S t U₀ u (n + 1) y' = 1
  rw [averagedGauge]
  change averagedGauge S t U₀ u n z * expMeanLog S (fun x =>
    (averagedGauge S t U₀ u n z)⁻¹ *
      blockTransport t (averaged S U₀ n) z (hS S) x *
      averagedGauge S t U₀ u n (ofs z (offP (hS S) x)) *
      (blockTransport t (averaged S U₀ n) z (hS S) x)⁻¹) = 1
  simp [hCentre, hChild, expMeanLog, LogM_one]

end

end CoreLean.RetainedGauge
