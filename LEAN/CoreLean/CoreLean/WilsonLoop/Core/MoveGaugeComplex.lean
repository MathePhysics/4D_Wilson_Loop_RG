module

public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock

/-!
# The gauge transformation of a gauged move over a complex configuration, on one block

Core, `lem:gauged-bound` and `lem:admissible-explicit` at a base `V = e^{ia₀A}U` with `A` in `𝔤^c`: the gauge transformation of `𝒢(H; V) = (e^{ia₀H}V)^g` has on a block of the determining set values in `G^c` within `Ct` of `1`, `t` the size of `H` on the block, whatever the
fields are elsewhere.  The proof of `prop:third-configuration`, "Boundary bonds", uses this at the second configuration.

* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem`: the statement on upstream's lattice;
* `DomainSeq.exists_moveGauge_moveC`: **the statement on ours**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedAdmissiblePair RetainedGaugedBound PairConcrete WalkLocal LatticePaths AverageHolo LatticeKappa MultiscaleAverages RelativeAverage WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **The transformation of a small complex move of a complex configuration on one block** (Core, `lem:gauged-bound`, `lem:admissible-pair`), on a sequence of domains: there are `ρ > 0` and `C > 0`, depending on `G` and the block size only, with the following property.  Let `Δ` be the
block of a point of the determining set, of the scale `a_j`, `U` a gauge field with `|U(∂p) - 1| ≤ α (a₀/a_j)²`, `α ≤ ρ`, at the plaquettes with corners in `Δ`, and `A`, `H` forms with values in `𝔤^c`, `a_j‖A‖ ≤ ρ`, and `a_j‖H‖ ≤ t ≤ ρ` on the bonds of `Δ`.  Then the
transformation of `e^{ia₀H}V` relative to `V = e^{ia₀A}U` has at the points of `Δ` values in `G^c`, within `Ct` of `1` with their inverses. -/
theorem exists_principalAdmissibleTransformation_moveC_mem (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, MoveSeq h S → ∀ (p : BPt S) (U : Config N (SequenceAverages.N0 S)) (A H : Form1 N (SequenceAverages.N0 S)) (α t : ℝ), IsGField G U → 0 ≤ α → α ≤ ρ → 0 ≤ t → t ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x → hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → A μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ ρ) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → H μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖H μ x‖ ≤ t) →
      ∀ x, S.ef x ∈ S.Δy p.val →
        principalAdmissibleTransformation S .mean (moveC U (aC S • A)) (moveC (moveC U (aC S • A)) (aC S • H)) x ∈ G.complexified ∧
          AnchorBound (principalAdmissibleTransformation S .mean (moveC U (aC S • A)) (moveC (moveC U (aC S • A)) (aC S • H)) x) (C * t) := by
  classical
  obtain ⟨c, C, K⟩ := exists_moveConst G hGc h hh
  have hc := K.c_pos
  have hL₁ : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  refine ⟨c / ((2 * h + 1 : ℕ) : ℝ) ^ 2, C, by positivity, K.C_pos, fun S hSq p U A H α t hU hα hαρ ht htρ hP hA hH x hx ↦ ?_⟩
  have hρc : c / ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ c := div_le_self hc.le (one_le_pow₀ hL₁)
  have hSL : (S.L : ℝ) = ((2 * h + 1 : ℕ) : ℝ) := by rw [← hSq.half]; exact_mod_cast L_eq S
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  -- blocks of the scale zero are points
  rcases Nat.eq_zero_or_pos p.val.1 with hp | hp
  · rw [principalAdmissibleTransformation_scale_zero S _ _ p hp x hx]
    exact ⟨G.complexified.one_mem, anchorBound_one (mul_nonneg K.C_pos.le ht)⟩
  have hsp : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  -- the gauge field, extended from the block to the region of the averages of the block
  obtain ⟨c', hc'⟩ := exists_determiningChart_centre S p
  have hratio : a0 S / sp S.L S.k p.val.1 = (((2 * h + 1 : ℕ) : ℝ) ^ p.val.1)⁻¹ := by
    have h₀ := a0_pos S
    change a0 S / ((S.L : ℝ) ^ p.val.1 * a0 S) = _
    rw [← hSL]
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    field_simp
  obtain ⟨U', -, hU', hUU', -, -, hP'⟩ := exists_move_chart_extension G S p U 0 c' hU hc' (β := α * (a0 S / sp S.L S.k p.val.1) ^ 2) (η := 0) (by positivity) le_rfl hP fun μ z _ _ ↦ ⟨by simpa using G.lie_subset_lieC G.zero_mem_lie, by simp⟩
  have hchart : DeterminingBlockPlaquetteChart S p U' α := by
    refine ⟨c', hc', fun μ ν z _ h₀ h₁ h₂ h₃ ↦ (hP' μ ν z h₀ h₁ h₂ h₃).trans ?_⟩
    have hpow : ((((2 * h + 1 : ℕ) : ℝ) ^ p.val.1)⁻¹) ^ 2 = ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ p.val.1 := by rw [inv_pow, inv_pow, pow_right_comm]
    rw [hSq.half, hratio, hpow, hSL]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_left hα (one_le_pow₀ hL₁)
  -- the forms, cut off outside the block
  have hcut {E : Form1 N (SequenceAverages.N0 S)} {s : ℝ} (hE : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val → E μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖E μ x‖ ≤ s) :
      ∃ E' : Form1 N (SequenceAverages.N0 S), (∀ μ z, E' μ z ∈ G.lieC) ∧ ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val → E μ z = E' μ z := by
    refine ⟨fun μ z ↦ if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then E μ z else 0, fun μ z ↦ ?_, fun μ z h₁ h₂ ↦ (ite_eq_left ⟨h₁, h₂⟩).symm⟩
    beta_reduce
    split_ifs with hz
    exacts [(hE μ z hz.1 hz.2).1, G.lie_subset_lieC G.zero_mem_lie]
  obtain ⟨A', hA', eA⟩ := hcut hA
  obtain ⟨H', hH', eH⟩ := hcut hH
  have hblock {z : Site (SequenceAverages.N0 S)} (hz : z ∈ blockSet S {p}) : S.ef z ∈ S.Δy p.val := (Set.mem_singleton_iff.1 hz) ▸ mem_determiningBlockOfFine S z
  have hsmall : SmallMove G S c U' A' H' α {p} := by
    refine ⟨hα, ?_, hU', fun q hq _ ↦ (Set.mem_singleton_iff.1 hq) ▸ hchart, fun μ z ↦ ⟨hA' μ z, hH' μ z⟩, fun μ z hz hz' ↦ ?_⟩
    · rw [hSL, mul_comm]
      exact (le_div_iff₀ (by positivity)).1 hαρ
    · rw [determiningBlock_local_spacing S p z (hblock hz), ← eA μ z (hblock hz) (hblock hz'), ← eH μ z (hblock hz) (hblock hz')]
      exact ⟨(hA μ z (hblock hz) (hblock hz')).2.trans hρc, (hH μ z (hblock hz) (hblock hz')).2.trans (htρ.trans hρc)⟩
  have hxB : x ∈ blockSet S {p} := mem_blockSet (Set.mem_singleton p) hx
  have hloc := principalAdmissibleTransformation_move_congr_on_determining_block S .mean p hSize (U₀ := moveC U (aC S • A)) (U₀' := moveC U' (aC S • A')) (A := H) (A' := H') (fun μ z h₁ h₂ ↦ by
    have e := hUU' μ z h₁ h₂
    have e' := eA μ z h₁ h₂
    simp only [moveC, Pi.smul_apply]
    rw [← e', ← e]) eH x hx
  rw [hloc, K.principal S hSq U' A' H' α {p} hsmall x hxB]
  exact ⟨(K.holo S hSq U' A' H' α {p} hsmall x hxB).2, K.size S hSq U' A' H' α {p} hsmall p (Set.mem_singleton p) hp t ht (htρ.trans hρc) (fun μ z h₁ h₂ ↦ (eH μ z h₁ h₂) ▸ (hH μ z h₁ h₂).2) x hx⟩

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete WalkLocal LatticePaths AverageHolo

variable {N : ℕ} [NeZero N]

/-- **The gauge transformation of a gauged move over a complex configuration** (Core, `def:gauged-move`, `lem:gauged-bound`): there are `ρ > 0` and `C > 0`, depending on `G` and `L ≥ 11` only, with the following property.  Let `Δ` be the cell of a site `x` of the layer `j`, let the
plaquettes of the gauge field `U` in `Δ` be at most `ρ (a₀/a_j)²`, and `A`, `H` forms with values in `𝔤^c`, `a_j‖A‖ ≤ ρ`, and `a_j‖H‖ ≤ t ≤ ρ` on the bonds of `Δ`.  Then the gauge transformation `g` of `𝒢(H; V) = (e^{ia₀H}V)^g`, `V = e^{ia₀A}U`, has at `x` a value in `G^c`,
within `Ct` of `1` with its inverse. -/
theorem exists_moveGauge_moveC (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ (U : GField G S.size) (A H : Form1 N S.size) (t : ℝ), 0 ≤ t → t ≤ ρ →
      ∀ (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx), ∀ x ∈ (S.cells j hj).sites y, D.toDomSeq.sc x = j → (∀ q ∈ plaquettesIn ((S.cells j hj).sites y), (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y), A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ) → (∀ b ∈ bondsIn ((S.cells j hj).sites y), H b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖H b.1 b.2‖ ≤ t) →
      D.moveGauge H (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) x ∈ G.complexified ∧ AnchorBound (D.moveGauge H (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) x) (C * t) := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨ρ, C, hρ, hC, K⟩ := exists_principalAdmissibleTransformation_moveC_mem G G.isClosed_mats ((L - 1) / 2) hL
    refine ⟨ρ, C, hρ, hC, ?_⟩
    intro S hS h11 hmT e he R _ D hRM U A H t ht htρ j hj y x hx hxj hP hA hH
    subst hS
    set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp_def
    have hxp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨hs, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
    obtain rfl : p.val.1 = j := hs.symm.trans hxj
    obtain rfl : D.bptSite p = y := (CubeGrid.mem_sites.1 hxp').symm.trans (CubeGrid.mem_sites.1 hx)
    have key := K D.toSeqDom ⟨rfl, h11, hmT, by exact_mod_cast hRM⟩ p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) (Form1.cast D.size_eq_N0 H) ρ t (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
      hρ.le le_rfl ht htρ (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ.le hP μ ν z)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ) hA)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ t) hH) (x.cast D.size_eq_N0) hxp
    rwa [moveC_cast_aC_smul] at key
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

end CoreLean.WilsonLoop.DomainSeq

end
