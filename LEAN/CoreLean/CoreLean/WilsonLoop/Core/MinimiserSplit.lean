module

public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.ComponentGeometry

@[expose] public section

/-! # The minimiser on a union of two separated sets

Core, `def:boundary-field`(i), with `FINDINGS.md`, F631. If a set `Q` divides the support `W` into two parts which have no plaquette, no bond of a layer,
and no block in common, the action, the regular fields, the constraints, and the axial gauge split into those of the parts. By the uniqueness of the axial
minimiser its values on the part outside `Q` depend on the data there only.

* `SupportField.splice`: the field which is `U'` in `Q` and `U` outside.
* `DomainSeq.Splits`: the separation.
* `DomainSeq.Splits.axialMinimiser_eq`: the locality. -/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

section Splice

variable {n : ℕ} [NeZero n] {W Q A : Finset (Site n)}

/-- The field on `W` which is `U'` at the bonds with the first end in `Q`, and `U` at the others. -/
def SupportField.splice (Q : Finset (Site n)) (U U' : SupportField G W) : SupportField G W := fun b => if b.1.2 ∈ Q then U' b else U b

theorem SupportField.splice_extend_off (U U' : SupportField G W) (B B' : GField G n) (hA : A ⊆ W) (hQ : ∀ x ∈ A, x ∉ Q) :
    EqOnBondsIn A ((U.splice Q U').extend B) (U.extend B') := fun b hb => by
  have h := mem_bondsIn.1 hb
  have hW : b ∈ bondsIn W := mem_bondsIn.2 ⟨hA h.1, hA h.2⟩
  rw [SupportField.extend_of_mem _ _ hW, SupportField.extend_of_mem _ _ hW]
  exact ite_eq_right (hQ _ h.1)

theorem SupportField.splice_extend_on (U U' : SupportField G W) (B B' : GField G n) (hA : A ⊆ W) (hQ : ∀ x ∈ A, x ∈ Q) :
    EqOnBondsIn A ((U.splice Q U').extend B) (U'.extend B') := fun b hb => by
  have h := mem_bondsIn.1 hb
  have hW : b ∈ bondsIn W := mem_bondsIn.2 ⟨hA h.1, hA h.2⟩
  rw [SupportField.extend_of_mem _ _ hW, SupportField.extend_of_mem _ _ hW]
  exact ite_eq_left (hQ _ h.1)

/-- The action of a field on the plaquettes of `W` which start in `Q`, or outside. -/
theorem SupportField.action_splice (hQ : ∀ p ∈ plaquettesIn W, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ Q) ∨ ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∉ Q)
    (U U' : SupportField G W) :
    (U.splice Q U').action = ∑ p ∈ (plaquettesIn W).filter (fun p => p.1 ∉ Q), (actionTerm (U.extend 1).toConfig p.2.1 p.2.2 p.1).re +
      ∑ p ∈ (plaquettesIn W).filter (fun p => p.1 ∈ Q), (actionTerm (U'.extend 1).toConfig p.2.1 p.2.2 p.1).re := by
  have hterm : ∀ {V V' : SupportField G W} {p : Site n × Fin 4 × Fin 4}, EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (V.extend 1) (V'.extend 1) →
      (actionTerm (V.extend 1).toConfig p.2.1 p.2.2 p.1).re = (actionTerm (V'.extend 1).toConfig p.2.1 p.2.2 p.1).re := fun {V V' p} h => by
    have h' : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (V.extend 1).toConfig (V'.extend 1).toConfig := fun b hb =>
      congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h b hb)
    simp only [actionTerm, plaq_congr_of_bondsIn h' subset_rfl]
  rw [SupportField.action, ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1 ∉ Q)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_) (Finset.sum_congr (Finset.filter_congr fun p _ => not_not) fun p hp => ?_)
  · obtain ⟨hp, hpQ⟩ := Finset.mem_filter.1 hp
    exact hterm (SupportField.splice_extend_off U U' 1 1 (mem_plaquettesIn.1 hp).2
      ((hQ p hp).resolve_left fun h => hpQ (h _ (plaqCorners_subset_iff.1 subset_rfl).1)))
  · obtain ⟨hp, hpQ⟩ := Finset.mem_filter.1 hp
    exact hterm (SupportField.splice_extend_on U U' 1 1 (mem_plaquettesIn.1 hp).2
      ((hQ p hp).resolve_right fun h => h _ (plaqCorners_subset_iff.1 subset_rfl).1 hpQ))

theorem SupportField.splice_self (U : SupportField G W) : U.splice Q U = U := funext fun _ => ite_self _

end Splice

namespace DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W Q : Finset (Site S.size)}
  {𝔱 : TransportRule G S} {hr : G.IsLogRadius r}

/-- **The chain step reads one cell** (Core, `def:chain-transport`, `lem:average`(ii)): the step of the order `m` at `x` reads the field on the bonds in
the cell of `T^{(m+1)}` which contains `x`. -/
theorem _root_.CoreLean.WilsonLoop.TransportRule.chainStep_congr_cell {m : ℕ} (hk : m + 1 ≤ S.k) (x : Site S.size) {F F' : GField G S.size}
    (h : EqOnBondsIn ((S.cells (m + 1) hk).unionSites {(S.cells (m + 1) hk).cubeOf x}) F F') : 𝔱.chainStep hr F m x = 𝔱.chainStep hr F' m x := by
  set Z := (S.cells (m + 1) hk).unionSites {(S.cells (m + 1) hk).cubeOf x} with hZ
  have hWm : (S.cells (m + 1) hk).IsUnion Z := CubeGrid.isUnion_unionSites _
  have hxm : x ∈ Z := CubeGrid.mem_unionSites.2 (mem_singleton_self _)
  have hdvd : (S.cells m (by omega)).side ∣ (S.cells (m + 1) hk).side := Scales.cells_side_dvd_cells (by omega) hk (by omega)
  have key (w : Site (S.cellNum m))
      (hw : CubeGrid.parent (S.cells m (by omega)) (S.cells (m + 1) hk) w =
        CubeGrid.parent (S.cells m (by omega)) (S.cells (m + 1) hk) ((S.cells m (by omega)).cubeOf x)) :
      (S.cells m (by omega)).centre w ∈ Z := by
    have h1 := CubeGrid.centre_mem_sites_parent hdvd w
    rw [hw, CubeGrid.parent_cubeOf hdvd x] at h1
    exact hWm x hxm h1
  rw [𝔱.chainStep_of_lt hr hk, 𝔱.chainStep_of_lt hr hk,
    𝔱.transport_congr m hk _ _ _ ((Scales.eqOnBlock_iff hk).2 fun μ w hw hw' ↦
      fieldAverage_apply_congr S hr hk hWm (fun μ y hy hy' ↦ h (μ, y) (mem_bondsIn.2 ⟨hy, hy'⟩))
        (Nat.le_succ m) μ w (key w hw) (key _ hw'))]

/-- **The set `Q` splits the problem on `W`**: two sites of a plaquette in `W`, of the cells of a bond of a layer in `W`, and of a cell of the block of a
site of `Ω₁` lie both in `Q` or both outside. -/
structure Splits (D : DomainSeq S e he R) (W Q : Finset (Site S.size)) : Prop where
  near : ∀ x ∈ W, ∀ y ∈ W, Blocks.dinf x y ≤ 1 → (x ∈ Q ↔ y ∈ Q)
  bond : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
    ∀ x ∈ S.bondCells hi b, ∀ y ∈ S.bondCells hi b, (x ∈ Q ↔ y ∈ Q)
  cell : ∀ m (hm : m + 1 ≤ S.k), ∀ x ∈ D.Ω (m + 1), ∀ y, (S.cells (m + 1) hm).cubeOf y = (S.cells (m + 1) hm).cubeOf x → (y ∈ Q ↔ x ∈ Q)

namespace Splits

variable (h : D.Splits W Q)
include h

theorem corners {p : Site S.size × Fin 4 × Fin 4} (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ W) :
    (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ Q) ∨ ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∉ Q := by
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨h0, h1, h2, h3⟩ := plaqCorners_subset_iff.1 hp
  have e1 := h.near _ h0 _ h1 ((Blocks.dinf_comm _ _).trans_le (dinf_add_unit _ _))
  have e2 := h.near _ h0 _ h2 ((Blocks.dinf_comm _ _).trans_le (dinf_add_unit _ _))
  have e3 := h.near _ h1 _ h3 ((Blocks.dinf_comm _ _).trans_le (dinf_add_unit _ _))
  by_cases hx : x ∈ Q
  · exact Or.inl (plaqCorners_subset_iff.2 ⟨hx, e1.1 hx, e2.1 hx, e3.1 (e1.1 hx)⟩)
  · refine Or.inr fun y hy hyQ => ?_
    have h4 : plaqCorners x μ ν ⊆ Qᶜ := plaqCorners_subset_iff.2 ⟨mem_compl.2 hx, mem_compl.2 (mt e1.2 hx), mem_compl.2 (mt e2.2 hx),
      mem_compl.2 (mt e3.2 (mt e1.2 hx))⟩
    exact mem_compl.1 (h4 hy) hyQ

/-- A bond all of whose plaquettes lie in `W` has all of them on one side. -/
theorem inner {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn W) : b ∈ innerBondsIn (W ∩ Q) ∨ b ∈ innerBondsIn (W \ Q) := by
  have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn W hb)).1
  by_cases hQ : b.2 ∈ Q
  · refine Or.inl (mem_innerBondsIn.2 fun ν hν => ?_)
    obtain ⟨h1, h2⟩ := mem_innerBondsIn.1 hb ν hν
    have s1 := (h.corners (p := (b.2, ν, b.1)) h1).resolve_right fun h3 => h3 _ (plaqCorners_subset_iff.1 subset_rfl).1 hQ
    have hm : b.2 ∈ plaqCorners (b.2 - unit _ ν) ν b.1 := by
      have h4 := (plaqCorners_subset_iff.1 (subset_rfl : plaqCorners (b.2 - unit _ ν) ν b.1 ⊆ _)).2.1
      rwa [sub_add_cancel] at h4
    have s2 := (h.corners (p := (b.2 - unit _ ν, ν, b.1)) h2).resolve_right fun h3 => h3 _ hm hQ
    exact ⟨fun y hy => mem_inter.2 ⟨h1 hy, s1 y hy⟩, fun y hy => mem_inter.2 ⟨h2 hy, s2 y hy⟩⟩
  · refine Or.inr (mem_innerBondsIn.2 fun ν hν => ?_)
    obtain ⟨h1, h2⟩ := mem_innerBondsIn.1 hb ν hν
    have s1 := (h.corners (p := (b.2, ν, b.1)) h1).resolve_left fun h3 => hQ (h3 _ (plaqCorners_subset_iff.1 subset_rfl).1)
    have hm : b.2 ∈ plaqCorners (b.2 - unit _ ν) ν b.1 := by
      have h4 := (plaqCorners_subset_iff.1 (subset_rfl : plaqCorners (b.2 - unit _ ν) ν b.1 ⊆ _)).2.1
      rwa [sub_add_cancel] at h4
    have s2 := (h.corners (p := (b.2 - unit _ ν, ν, b.1)) h2).resolve_left fun h3 => hQ (h3 _ hm)
    exact ⟨fun y hy => mem_sdiff.2 ⟨h1 hy, s1 y hy⟩, fun y hy => mem_sdiff.2 ⟨h2 hy, s2 y hy⟩⟩

/-- Two regular fields give a regular field. -/
theorem regular {hG : G.LieInput} {α : ℝ} {U U' : SupportField G W} (hU : U ∈ regularFields D W hG α) (hU' : U' ∈ regularFields D W hG α) :
    U.splice Q U' ∈ regularFields D W hG α := by
  have hc : ∀ {A : Finset (Site S.size)} {F F' : GField G S.size}, EqOnBondsIn A F F' → EqOnBondsIn A F.toConfig F'.toConfig := fun h b hb =>
    congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h b hb)
  refine ⟨fun j hj p hp => ?_, fun j hj b hb hbj => ?_⟩
  · have hpW : plaqCorners p.1 p.2.1 p.2.2 ⊆ W := (mem_plaquettesIn.1 hp).2.trans inter_subset_left
    rcases h.corners hpW with hQ | hQ
    · rw [plaqDev_congr (hc (SupportField.splice_extend_on U U' 1 1 hpW hQ))]
      exact hU'.1 j hj p hp
    · rw [plaqDev_congr (hc (SupportField.splice_extend_off U U' 1 1 hpW hQ))]
      exact hU.1 j hj p hp
  · rcases h.inner hb with hQ | hQ
    · rw [current_congr_of_eqOnBondsIn _ hG (hc (SupportField.splice_extend_on U U' 1 1 inter_subset_left fun x hx => (mem_inter.1 hx).2)) hQ]
      exact hU'.2 j hj b hb hbj
    · rw [current_congr_of_eqOnBondsIn _ hG (hc (SupportField.splice_extend_off U U' 1 1 sdiff_subset fun x hx => (mem_sdiff.1 hx).2)) hQ]
      exact hU.2 j hj b hb hbj

/-- Two fields with data give a field with the data pieced together. -/
theorem data (hWL : D.ContainsLayerBlocks W) {V V' V'' : Data G S} {U U' : SupportField G W} (hU : U ∈ fieldsWithData hr D W V)
    (hU' : U' ∈ fieldsWithData hr D W V')
    (hoff : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W → (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      (S.cells j hj).centre b.2 ∉ Q → V j b.1 b.2 = V'' j b.1 b.2)
    (hon : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W → (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      (S.cells j hj).centre b.2 ∈ Q → V' j b.1 b.2 = V'' j b.1 b.2) :
    U.splice Q U' ∈ fieldsWithData hr D W V'' := by
  intro j hj b hb h1 h2
  have hc := hWL j hj b hb h1 h2
  have hside := h.bond j hj b hb h1 h2
  have hm := S.centre_mem_bondCells_left hj b
  by_cases hQ : (S.cells j hj).centre b.2 ∈ Q
  · rw [← hon j hj b hb h1 h2 hQ, ← hU' j hj b hb h1 h2]
    exact fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' =>
      SupportField.splice_extend_on U U' _ _ hc (fun y hy => (hside _ hm y hy).1 hQ) (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
  · rw [← hoff j hj b hb h1 h2 hQ, ← hU j hj b hb h1 h2]
    exact fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' =>
      SupportField.splice_extend_off U U' _ _ hc (fun y hy => mt (hside _ hm y hy).2 hQ) (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)

/-- Two fields in the axial gauge give one in the axial gauge. -/
theorem axial (hΩ1 : D.Ω 1 ⊆ W) {V V' V'' : Data G S} {U U' : SupportField G W} (hU : D.IsAxialGaugeOn W 𝔱 hr V U)
    (hU' : D.IsAxialGaugeOn W 𝔱 hr V' U') : D.IsAxialGaugeOn W 𝔱 hr V'' (U.splice Q U') := by
  refine (D.isAxialGauge_iff 𝔱 hr).2 fun x m hm => ?_
  have hk : m + 1 ≤ S.k := D.lt_k_of_lt_sc hm
  have hxm : x ∈ D.Ω (m + 1) := D.Ω_anti (show m + 1 ≤ D.toDomSeq.sc x by omega) (mem_sdiff.1 (D.mem_sdiff_sc x)).1
  have hU0 : (S.cells (m + 1) hk).IsUnion (D.Ω (m + 1)) := D.isUnion_cells hk
  have hZ : (S.cells (m + 1) hk).unionSites {(S.cells (m + 1) hk).cubeOf x} ⊆ W := fun y hy => by
    have hy' : (S.cells (m + 1) hk).cubeOf y = (S.cells (m + 1) hk).cubeOf x := mem_singleton.1 (CubeGrid.mem_unionSites.1 hy)
    exact hΩ1 (D.Ω_anti (show 1 ≤ m + 1 by omega) (hU0 x hxm (CubeGrid.mem_sites.2 hy')))
  have hc : ∀ y ∈ (S.cells (m + 1) hk).unionSites {(S.cells (m + 1) hk).cubeOf x}, (y ∈ Q ↔ x ∈ Q) := fun y hy =>
    h.cell m hk x hxm y (mem_singleton.1 (CubeGrid.mem_unionSites.1 hy))
  by_cases hQ : x ∈ Q
  · exact (TransportRule.chainStep_congr_cell hk x (SupportField.splice_extend_on U U' _ _ hZ fun y hy => (hc y hy).2 hQ)).trans
      ((D.isAxialGauge_iff 𝔱 hr).1 hU' x m hm)
  · exact (TransportRule.chainStep_congr_cell hk x (SupportField.splice_extend_off U U' _ _ hZ fun y hy => mt (hc y hy).1 hQ)).trans
      ((D.isAxialGauge_iff 𝔱 hr).1 hU x m hm)

/-- **The axial minimiser outside `Q` depends on the data outside `Q` only.** -/
theorem axialMinimiser_eq [NeZero R] (hRM : 2 * S.L ≤ R * S.L ^ e) (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W) (hΩ1 : D.Ω 1 ⊆ W)
    {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) {V V' : Data G S} (hV : IsRegularData hr D W V a₁v)
    (hV' : IsRegularData hr D W V' a₁v)
    (hoff : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W → (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W →
      (S.cells j hj).centre b.2 ∉ Q → V j b.1 b.2 = V' j b.1 b.2) (b : bondsIn W) (hb : b.1.2 ∉ Q) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V b = axialMinimiser hr D W hG 𝔱 a₀v a₁v V' b := by
  obtain ⟨⟨⟨hU, hUd⟩, hUm⟩, hUa⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H ha₁ hV
  obtain ⟨⟨⟨hU', hUd'⟩, hUm'⟩, hUa'⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL hW H ha₁ hV'
  set U := axialMinimiser hr D W hG 𝔱 a₀v a₁v V with hUdef
  set U' := axialMinimiser hr D W hG 𝔱 a₀v a₁v V' with hUdef'
  have hact := SupportField.action_splice (G := G) (Q := Q) (W := W) fun p hp => h.corners (mem_plaquettesIn.1 hp).2
  have hmin : IsMinimal hr D W hG a₀v V' (U.splice Q U') := by
    refine ⟨⟨h.regular hU hU', h.data hWL hUd hUd' hoff fun _ _ _ _ _ _ _ => rfl⟩, fun Z hZ => ?_⟩
    have h1 : U.action ≤ (Z.splice Q U).action := hUm ⟨h.regular hZ.1 hU,
      h.data hWL hZ.2 hUd (fun j hj b hb h1 h2 h3 => (hoff j hj b hb h1 h2 h3).symm) fun _ _ _ _ _ _ _ => rfl⟩
    have h2 : U'.action ≤ (U'.splice Q Z).action := hUm' ⟨h.regular hU' hZ.1,
      h.data hWL hUd' hZ.2 (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl⟩
    have e1 := hact U U
    have e2 := hact U' U'
    have e3 := hact Z Z
    rw [SupportField.splice_self] at e1 e2 e3
    rw [e1, hact Z U] at h1
    rw [e2, hact U' Z] at h2
    show (U.splice Q U').action ≤ Z.action
    rw [hact U U', e3]
    linarith only [h1, h2]
  have e := eq_axialMinimiser hRM hWL hW H ha₁ hV' hmin (h.axial (V'' := V') hΩ1 hUa hUa')
  exact (ite_eq_right hb).symm.trans (congrFun e b)

end Splits

end DomainSeq

end WilsonLoop

end CoreLean

end
