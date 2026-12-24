module

public import CoreLean.GridDG15

@[expose] public section

/-! # `lem:derived-grid-maps`, DG7a: the constants, the layer bonds outside the support, and the data in `G`

* `DerivedConstants.recast`: the constants of `def:derived-minimiser` for a second setting with the same `L`; only the
  uniform theorem refers to `L`, and every number is the same.
* `rlb_of_pos`: on a support with its collar, a layer bond of a positive scale has both ends in the support (its end in
  `Ω_j` lies in `Ω_1`, and the other end lies in `Ω_{j-1}` by the separation of the domains, or within `a_1` of `Ω_1`).
* `layerData_not_rlb`: so a layer bond outside the retained ones has the scale `0`, and the data of a supported field
  there are the value `1` of the field outside its support.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The constants of `def:derived-minimiser` for a second setting with the same `L`.** -/
def DerivedConstants.recast {hG : G.LieInput} {L L' : ℕ} (P : DerivedConstants hG L) (h : L' = L) :
    DerivedConstants hG L' :=
  ⟨P.m₁, P.R₁, P.R₂, P.aV0, P.aV1, P.B₃, P.C_d, P.C_d', P.δMax, P.aV1', P.Cmm, P.B₆, P.B₆', P.δ, P.ϱ, P.βb,
    P.one_le_C_d, P.C_d'_pos, P.aV1'_pos, P.aV1'_le, P.B₆_nonneg, P.B₆'_nonneg, P.B₆_le, P.δ_pos, P.δ_le,
    P.βb_pos, P.βb_lt_one, fun S hS => P.uniform S (hS.trans h)⟩

end RetainedSmallField

namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

/-- **A layer bond of a positive scale has both ends in a support with its collar.** -/
lemma rlb_of_pos (S : SeqDom) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) (hj : 1 ≤ c.1.1) :
    c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' W) := by
  obtain ⟨hk, hlat, hor, hn1, hn2⟩ := c.property
  set j := c.1.1 with hj_def
  -- a point within `a_j` of a point of `Ω_j` is within `2a_1` of a point of `Ω_1`
  have hnear : ∀ {r q : Tor (ellT S.L S.mT)}, q ∈ S.Ω j → dist r q ≤ sp S.L S.k j →
      ∃ y ∈ S.Ω 1, dist r y ≤ 2 * sp S.L S.k 1 := by
    intro r q hq hrq
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 1 := by omega
      rw [hj1] at hq hrq
      refine ⟨q, hq, ?_⟩
      have := Lattices.sp_pos (k := S.k) S.Lpos 1
      linarith
    · obtain ⟨d, hd⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
      rw [hd] at hq hrq
      have hrΩ : r ∈ S.Ω d := by
        by_contra hns
        have hsep := S.sep d (by omega) (by omega) ⟨r, hns⟩ ⟨q, hq⟩
        have h2 := setDist_le (show r ∈ (S.Ω d)ᶜ from hns) hq
        have hsp : sp S.L S.k (d + 1) = S.L * sp S.L S.k d := by
          simp only [Lattices.sp, pow_succ]; ring
        have hspd := Lattices.sp_pos (k := S.k) S.Lpos d
        have hRMr : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
        have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
        rw [hsp] at hrq
        nlinarith
      refine ⟨r, S.Ω_anti (by omega) hrΩ, ?_⟩
      rw [dist_self]
      exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le
  have hcol : ∀ s : Site (SequenceAverages.N0 S), (∃ q ∈ S.Ω j, dist (S.ef s) q ≤ sp S.L S.k j) → s ∈ W := by
    rintro s ⟨q, hq, hd⟩
    obtain ⟨y, hy, hdy⟩ := hnear hq hd
    exact hW s y hy hdy
  have e0 := BlockFormDirichlet.LayerBump.ef_initialFine S c
  have e1 : S.ef (ofs (BlockFormDirichlet.LayerBump.initialFine S c) (Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ))) =
      c.1.2.1 + step S j c.1.2.2 := by
    rw [ef_ofs_single S rfl, e0]
  have hdb : dist c.1.2.1 (c.1.2.1 + step S j c.1.2.2) ≤ sp S.L S.k j := by
    rw [← CoreLean.SFBounds.bend_eq_step]; exact S.dist_bend j c.1.2.1 c.1.2.2
  have hsp0 : (0 : ℝ) ≤ sp S.L S.k j := (Lattices.sp_pos S.Lpos _).le
  refine rlb_of_ends S (L₀ := S.L) rfl (hcol _ ?_) (hcol _ ?_)
  · rcases hor with h | h
    · exact ⟨_, h, by rw [e0, dist_self]; exact hsp0⟩
    · exact ⟨_, h, by rw [e0]; exact hdb⟩
  · rcases hor with h | h
    · exact ⟨_, h, by rw [e1, dist_comm]; exact hdb⟩
    · exact ⟨_, h, by rw [e1, dist_self]; exact hsp0⟩

/-- **The data of a supported field at a layer bond which is not retained are `1`.** -/
lemma layerData_not_rlb [NeZero N] (S : SeqDom) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) (c : LBond S)
    (hc : c ∉ BlockFormDirichlet.retainedLayerBonds S (S.ef '' W)) :
    layerData S (supportedConfigValue S W U) c = 1 := by
  have hj : c.1.1 = 0 := by
    by_contra h
    exact hc (rlb_of_pos S hW hRM c (by omega))
  obtain ⟨⟨j, p, μ⟩, hcp⟩ := c
  simp only at hj
  subst hj
  have hnb : BlockFormDirichlet.LayerBump.initialFine S ⟨(0, p, μ), hcp⟩ ∉ bondsOf W μ := by
    intro hb
    apply hc
    refine rlb_of_ends S (L₀ := S.L) rfl hb.1 ?_
    have e : ofs (BlockFormDirichlet.LayerBump.initialFine S ⟨(0, p, μ), hcp⟩)
        (Pi.single μ ((S.L ^ 0 : ℕ) : ℤ)) = BlockFormDirichlet.LayerBump.initialFine S ⟨(0, p, μ), hcp⟩ + unit _ μ := by
      have := ofs_add_single (BlockFormDirichlet.LayerBump.initialFine S ⟨(0, p, μ), hcp⟩) 0 μ 1
      rw [zero_add, GridMaps.ofs_zero, one_smul] at this
      rw [pow_zero, Nat.cast_one]
      exact this
    rw [e]
    exact hb.2
  show supportedConfigValue S W U μ (crd S 0 p) = 1
  unfold supportedConfigValue
  split_ifs with h
  · exact absurd h hnb
  · rfl

end GridMaps
end CoreLean
