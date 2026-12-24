module

public import CoreLean.RAF1
public import CoreLean.RetainedCriticalRegularVariation

@[expose] public section

/-! # `prop:action-fluctuation`, RAF2: `U_{n+1}` is critical for the old sequence (R1)

The remark after `def:step-setting`: "`U_{n+1}` … is critical for the old sequence, since a `1`-form with vanishing
averages of the order `n` has vanishing averages of the order `n + 1`". A real form `A` with `QA = 0` for the old
sequence has `QA = 0` for the new one: on the layer bonds of scale `≤ n` the two averages are the same rows; at a bond
`c` of `Γ_{n+1}` the average `Q_{n+1}A(c)` is the one-step average of `Q_nA` restricted to the bonds of the two blocks of
the ends of `c` (`Qlin_restrict`), whose points lie within `(3/2)a_{n+1}` of the end of `c` in `Ω_{n+1}`, hence in `Ω_n`
(`lem:layer-bonds`(i), `RM ≥ 2L`), so that these bonds are bonds of the layer `n` of the old sequence, where `Q_nA = 0`;
there are no bonds of scale `> n + 1` (`Ω_{n+2} = ∅`).
* `isLayerBond_oldSeq_of_le`, `box_point_mem_Ω`, `critical_oldSeq`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => fun g : GLN => LogM (g : Mat)

/-- A layer bond of the new sequence of scale `≤ n` is a layer bond of the old one. -/
theorem isLayerBond_oldSeq_of_le (S : SeqDom) {n : ℕ} (q : ℕ × Tor (ellT S.L S.mT) × Fin 4)
    (hq : IsLayerBond S q) (hle : q.1 ≤ n) : IsLayerBond (oldSeq S n) q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have e1 : (oldSeq S n).Ω q.1 = S.Ω q.1 := oldSeq_Ω_le S hle
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · change _ ∈ (oldSeq S n).Ω q.1 ∨ _ ∈ (oldSeq S n).Ω q.1
    rw [e1]; exact h3
  · change _ ∉ (oldSeq S n).Ω (q.1 + 1)
    rcases hle.lt_or_eq with hlt | heq
    · rw [oldSeq_Ω_le S hlt]; exact h4
    · rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
  · change _ ∉ (oldSeq S n).Ω (q.1 + 1)
    rcases hle.lt_or_eq with hlt | heq
    · rw [oldSeq_Ω_le S hlt]; exact h5
    · rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _

/-- The level-`(n+1)` neighbours are within `a_{n+1}`. -/
theorem dist_levelPoint_succ (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) (i : Fin 4) :
    dist (levelPoint S j x) (levelPoint S j (x + unit _ i)) ≤ sp S.L S.k j := by
  rw [RetainedInteriorStraddling.levelPoint_step S hj, ← SFBounds.bend_eq_step]
  exact S.dist_bend j _ i

/-- **The points of the two blocks of a bond of `Γ_{n+1}` lie in `Ω_n`.** -/
theorem box_point_mem_Ω (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (x : Level[S,n + 1]) (i : Fin 4)
    (hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ i) ∈ S.Ω (n + 1))
    (p : Level[S,n]) (hp : InBoxB (up (hS S) S.mT S.k n x) (hS S) i p) :
    levelPoint S n p ∈ S.Ω n := by
  have hSize := RetainedInteriorAveragesStep.level_size S hn
  have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  have hk : n + 1 ≤ S.k := hn
  have hParent (w : Level[S,n + 1]) (q : Level[S,n]) (hq : Bm (up (hS S) S.mT S.k n w) (hS S) q) :
      RetainedInteriorParentChain.parent S n q = w := by
    rw [← StraightExtension.ofs_rep (up (hS S) S.mT S.k n w) (hS S) q]
    exact parent_of_child S hn w _ hq
  -- the parent of `p` is an end of the bond
  obtain ⟨w, hw, hpw⟩ : ∃ w, (w = x ∨ w = x + unit _ i) ∧ RetainedInteriorParentChain.parent S n p = w := by
    rcases hp with hp | hp
    · exact ⟨x, Or.inl rfl, hParent x p hp⟩
    · exact ⟨x + unit _ i, Or.inr rfl, hParent _ p (bp_is_next_bm S hn hRoom x i p hp)⟩
  have hCell := RetainedInteriorParentChain.parent_cell S hn p
  rw [hpw] at hCell
  have hdp : dist (levelPoint S n p) (levelPoint S (n + 1) w) ≤ sp S.L S.k (n + 1) / 2 := by
    rw [dist_eq_norm]; exact mem_cell.1 hCell
  have hd := dist_levelPoint_succ S hk x i
  have hs := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hfin : ∃ e ∈ S.Ω (n + 1), dist (levelPoint S n p) e ≤ 3 / 2 * sp S.L S.k (n + 1) := by
    rcases hw with rfl | rfl
    · rcases hIn with h | h
      · exact ⟨_, h, by linarith⟩
      · refine ⟨_, h, ?_⟩
        have := dist_triangle (levelPoint S n p) (levelPoint S (n + 1) w) (levelPoint S (n + 1) (w + unit _ i))
        linarith
    · rcases hIn with h | h
      · refine ⟨_, h, ?_⟩
        have := dist_triangle (levelPoint S n p) (levelPoint S (n + 1) (x + unit _ i)) (levelPoint S (n + 1) x)
        rw [dist_comm (levelPoint S (n + 1) (x + unit _ i))] at this
        linarith
      · exact ⟨_, h, by linarith⟩
  obtain ⟨e, he, hde⟩ := hfin
  have := S.layer_bonds_i_two hRM hk he hde
  simpa using this

/-- **(R1)** A critical field of the new sequence is critical for the old sequence. -/
theorem critical_oldSeq {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (hΩ2 : S.Ω (n + 2) = ∅) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {U : Config N (SequenceAverages.N0 S)}
    (hU : CriticalField S hG U) : CriticalField (oldSeq S n) hG U := by
  classical
  intro A hA hQ
  -- the rows of the old sequence
  have hRow (j : ℕ) (i : Fin 4) (x : Level[S, j])
      (hc : IsLayerBond (oldSeq S n) (j, levelPoint S j x, i)) :
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j A i x = 0 := by
    let c : LBond (oldSeq S n) := ⟨_, hc⟩
    have h := congrFun hQ c
    change Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j A i
      (crd S j (levelPoint S j x)) = 0 at h
    rwa [RetainedInteriorStraddling.levelCoordinates S hc.1 x] at h
  refine hU A hA ?_
  funext c
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  change Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U j A μ (crd S j y) = 0
  by_cases hjn : j ≤ n
  · exact congrFun hQ ⟨(j, y, μ), isLayerBond_oldSeq_of_le S _ hc hjn⟩
  · by_cases hj1 : j = n + 1
    · subst hj1
      have hk : n + 1 ≤ S.k := hn
      have hyT := hc.2.1
      set x := crd S (n + 1) y with hxdef
      have hy : levelPoint S (n + 1) x = y := levelPoint_crd S hk hyT
      have hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1) := by
        rw [RetainedInteriorStraddling.levelPoint_step S hk, hy]; exact hc.2.2.1
      have hSize := RetainedInteriorAveragesStep.level_size S hn
      have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
      let z := up (hS S) S.mT S.k n x
      let D := Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U n A
      have hRestrict : restrictF D (InBoxB z (hS S) μ) = 0 := by
        funext ν p
        by_cases hp : InBoxB z (hS S) μ p ∧ InBoxB z (hS S) μ (p + unit _ ν)
        · have h1 := box_point_mem_Ω S hn hRM x μ hIn p hp.1
          have hnk : n ≤ S.k := hn.le
          have hcL : IsLayerBond (oldSeq S n) (n, levelPoint S n p, ν) := by
            refine ⟨hnk, levelPoint_mem_lattice S hnk p, ?_, ?_, ?_⟩
            · left; change _ ∈ (oldSeq S n).Ω n; rw [oldSeq_Ω_le S le_rfl]; exact h1
            · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
            · change _ ∉ (oldSeq S n).Ω (n + 1); rw [oldSeq_Ω_gt S (by omega)]; exact Set.notMem_empty _
          have h := hRow n ν p hcL
          simpa only [restrictF, ite_eq_left hp, Pi.zero_apply, D] using h
        · simp only [restrictF, ite_eq_right hp, Pi.zero_apply]
      change Qlin (averaged S U n) z μ (hS S) D = 0
      rw [LocalLevels.Qlin_restrict hRoom, hRestrict, map_zero]
    · exfalso
      have hj2 : n + 2 ≤ j := by omega
      have hsub : S.Ω j ⊆ S.Ω (n + 2) := S.Ω_anti hj2
      rw [hΩ2] at hsub
      rcases hc.2.2.1 with h | h <;> exact hsub h

end

end RetainedUnit
end CoreLean
