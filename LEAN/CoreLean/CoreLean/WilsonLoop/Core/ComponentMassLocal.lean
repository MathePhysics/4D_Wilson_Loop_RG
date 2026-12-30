module

public import CoreLean.WilsonLoop.Core.ComponentMass
public import CoreLean.WilsonLoop.Core.TermFibre
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.NestedLabels
public import CoreLean.WilsonLoop.Core.BoxPlaquettes

/-!
# The factor of a component reads the fields near the component

The components of the region `Z_n` of large fields are unions of cubes of `𝗋_n`, so a site of `Z_n`
at a distance of at most the side of such a cube from a component lies in the component.  Hence a
bond of `T^{(n)}` near a component is a bond of its fields or a bond which carries the Haar measure,
and the density under the integral `𝔗_n(X)` is a function of the fields of `X` and of the Haar
distributed field near `X`: it does not depend on the fields of the other components (Core,
`def:component-factor`, "at the given fields of `Z`").

## Main statements

* `CoreLean.WilsonLoop.Label.mem_component_of_dinf_le`: the separation of the components.
* `CoreLean.WilsonLoop.CoreTerm.toBlock_replace_congr`: the field near a component.
* `CoreLean.WilsonLoop.CoreTerm.massDensity_congr_near`, `massDensity_congr`: the locality of the density.

## References

* Core, `def:component-factor`, `def:density`(iv), `lem:step-component-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Label

variable {ℓ : Label C n}

/-- The sites of a preconnected subset of `Z_n` lie in one component. -/
theorem compAt_eq_of_isDinfPreconnected {A : Finset (Site C.size)} (hA : IsDinfPreconnected A)
    (hAZ : A ⊆ ℓ.Z n) {x y : Site C.size} (hx : x ∈ A) (hy : y ∈ A) : ℓ.compAt y = ℓ.compAt x := by
  classical
  have hside : 1 ≤ (C.pi n ℓ.ord_le).side := (C.pi n ℓ.ord_le).side_pos
  rcases isDinfPreconnected_iff.1 hA (univ.filter fun z ↦ ℓ.compAt z = ℓ.compAt x)
    fun a ha b hb hab h1 ↦ mem_filter.2 ⟨mem_univ _, (compAt_eq_of_dinf_le (hAZ ha) (hAZ hb)
      (hab.trans hside)).trans (mem_filter.1 h1).2⟩ with h1 | h1
  · exact (mem_filter.1 (h1 hy)).2
  · exact (disjoint_left.1 h1 hx (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim

/-- **The components of `Z_n` are separated by cubes of `𝗋_n`**: a site of `Z_n` at a distance of at
most the side of a cube of `𝗋_n` from a component lies in the component. -/
theorem mem_component_of_dinf_le (h : (C.r n ℓ.ord_le).IsUnion (ℓ.Λ n))
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {x y : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hy : y ∈ ℓ.Z n)
    (hxy : dinf y x ≤ (C.r n ℓ.ord_le).side) : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
  have hxZ := unionSites_subset_Z_of_mem_largeComponents hX hx
  have hZ : (C.r n ℓ.ord_le).IsUnion (ℓ.Z n) := h.compl
  have ht : Touch ((C.r n ℓ.ord_le).cubeOf y) ((C.r n ℓ.ord_le).cubeOf x) :=
    near_of_dinf_le_mul_side (by rwa [one_mul])
  obtain ⟨y', hy', x', hx', h1⟩ := (C.r n ℓ.ord_le).exists_dinf_le_one_of_touch ht
  have e1 : ℓ.compAt x' = ℓ.compAt x := compAt_eq_of_isDinfPreconnected
    ((C.r n ℓ.ord_le).isDinfPreconnected_sites _) (hZ x hxZ) ((C.r n ℓ.ord_le).mem_sites_cubeOf x) hx'
  have e2 : ℓ.compAt y' = ℓ.compAt y := compAt_eq_of_isDinfPreconnected
    ((C.r n ℓ.ord_le).isDinfPreconnected_sites _) (hZ y hy) ((C.r n ℓ.ord_le).mem_sites_cubeOf y) hy'
  have e3 : ℓ.compAt x' = ℓ.compAt y' := compAt_eq_of_dinf_le (hZ y hy hy') (hZ x hxZ hx')
    (h1.trans (C.pi n ℓ.ord_le).side_pos)
  rw [← compAt_eq_of_mem hX hx, ← e1, e3, e2]
  exact mem_unionSites_compAt hy

/-- A bond which is not Haar distributed has an end in `Z_n`. -/
theorem exists_mem_Z_of_notMem_haarBonds {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ ℓ.haarBonds) :
    (C.cells n ℓ.ord_le).centre b.2 ∈ ℓ.Z n ∨
      (C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1) ∈ ℓ.Z n := by
  by_cases hi : b ∈ ℓ.innerBonds
  · have hrel : b ∈ ℓ.relicBonds := by_contra fun h ↦ hb (ℓ.mem_haarBonds.2 ⟨hi, h⟩)
    obtain ⟨q, hq, hqn, hbq⟩ := ℓ.mem_relicBonds.1 hrel
    have hZ : q.2 ⊆ ℓ.Z n := fun x hx ↦ mem_compl.2 fun h ↦
      disjoint_left.1 (ℓ.relic_disjoint_Λ q hq) hx (hqn ▸ h)
    exact (Scales.mem_bondsMeeting.1 hbq).imp (fun h ↦ hZ h) fun h ↦ hZ h
  · exact .inl (ℓ.compl_Ω_subset_Z n (mem_compl.2 fun h ↦
      hi (Scales.mem_bondsMeeting.2 (Or.inl h))))

variable [NeZero N] [CompactSpace G.carrier]

/-- **The factor of a component reads the data of the component only.** -/
theorem componentFactorExponent_congr {X : Finset (C.pi n ℓ.ord_le).Idx} {V V' : Data G C.toScales} (h : ℓ.IsComponentData X V V')
    {c : DensityConstants C G} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {w : Site C.size → ℝ} :
    ℓ.componentFactorExponent X c heM₁ a w V = ℓ.componentFactorExponent X c heM₁ a w V' := by
  have h' : ∀ V₁, ℓ.IsComponentData X V V₁ ↔ ℓ.IsComponentData X V' V₁ := fun V₁ ↦
    ⟨fun h1 k hk b hb ↦ (h1 k hk b hb).trans (h k hk b hb).symm, fun h1 k hk b hb ↦ (h1 k hk b hb).trans (h k hk b hb)⟩
  unfold componentFactorExponent componentConfigs
  simp only [h']

end Label

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm}

/-- A site within the side of a cube of `𝗋_n` of a component lies in `X^{∼1}`. -/
theorem _root_.CoreLean.WilsonLoop.Label.mem_componentNbhd_of_dinf_le {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {z : Site C.size}
    (h : ∃ y ∈ (C.pi n ℓ.ord_le).unionSites X, dinf z y ≤ (C.r n ℓ.ord_le).side) : z ∈ ℓ.componentNbhd X 1 := by
  obtain ⟨y, hy, hd⟩ := h
  exact mem_unionSites.2 (mem_enlargeIter.2 ⟨_, mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, hy, rfl⟩, (CubeGrid.near_of_dinf_le_mul_side (hd.trans_eq (one_mul _).symm)).symm⟩)

/-- **The field near a component** is a function of the fields of the component and of the Haar
distributed field near it: at a bond with both ends within a cube of `𝗋_n` of the component. -/
theorem toBlock_replace_congr (X : t.label.largeComponents) {x x' : t.Field}
    (hx : ∀ b (hb : b ∈ t.haarBonds), b ∈ C.bondsWithin n t.label.ord_le (t.label.componentNbhd X.1 1) → (f.split x).1 ⟨b, hb⟩ = (f.split x').1 ⟨b, hb⟩) (ψ : f.Φ X) {b : Fin 4 × Site (C.cellNum n)}
    (h1 : ∃ z ∈ (C.pi n t.label.ord_le).unionSites X.1,
      dinf ((C.cells n t.label.ord_le).centre b.2) z ≤ (C.r n t.label.ord_le).side)
    (h2 : ∃ z ∈ (C.pi n t.label.ord_le).unionSites X.1,
      dinf ((C.cells n t.label.ord_le).centre (b.2 + unit _ b.1)) z ≤ (C.r n t.label.ord_le).side) :
    t.toBlock (f.replace X x ψ) b.1 b.2 = t.toBlock (f.replace X x' ψ) b.1 b.2 := by
  by_cases hb : b ∈ t.haarBonds
  · rw [f.toBlock_eq, f.toBlock_eq, GField.glue_of_mem hb, GField.glue_of_mem hb, f.split_replace,
      f.split_replace]
    exact hx b hb (Scales.mem_bondsWithin.2 ⟨Label.mem_componentNbhd_of_dinf_le h1, Label.mem_componentNbhd_of_dinf_le h2⟩)
  · have hX : t.label.largeComponents.Nonempty := ⟨X.1, X.2⟩
    have hn : 1 ≤ n := by
      obtain ⟨z, hz⟩ := unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents X.2)
      have hz' := Label.unionSites_subset_Z_of_mem_largeComponents X.2 hz
      by_contra h0
      obtain rfl : n = 0 := by omega
      exact mem_compl.1 hz' (by rw [t.label.Λ_zero]; exact mem_univ z)
    have hΛ := t.formation.confinedRelics.1 n le_rfl hn
    refine f.toBlock_eq_of_mem_componentBonds X (by simp) (mem_sdiff.2
      ⟨Scales.mem_bondsMeeting.2 ?_, hb⟩)
    refine (Label.exists_mem_Z_of_notMem_haarBonds hb).imp (fun h ↦ ?_) fun h ↦ ?_
    · obtain ⟨z, hz, hd⟩ := h1
      exact Label.mem_component_of_dinf_le hΛ X.2 hz h hd
    · obtain ⟨z, hz, hd⟩ := h2
      exact Label.mem_component_of_dinf_le hΛ X.2 hz h hd

/-- The data of a term are data of the component at two points with the same fields of the component and the same Haar distributed field near it. -/
theorem isComponentData_of_split_eq (hf : f.StateLocal) (X : t.label.largeComponents) {x x' : t.Field}
    (hx₀ : ∀ b (hb : b ∈ t.haarBonds), b ∈ C.bondsWithin n t.label.ord_le (t.label.componentNbhd X.1 1) → (f.split x).1 ⟨b, hb⟩ = (f.split x').1 ⟨b, hb⟩) (hx : (f.split x).2 X = (f.split x').2 X) : t.label.IsComponentData X.1 (t.data x) (t.data x') := by
  intro k hk b hb
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
    obtain ⟨-, h1, h2⟩ := t.label.toDomainSeq.mem_layerBonds.1 hb1
    have hZ : ∀ z, z ∉ t.label.Ω (k + 1) → z ∈ t.label.Z n := fun z hz ↦
      t.label.compl_Ω_subset_Z n (mem_compl.2 fun h ↦ hz (t.label.toDomainSeq.Ω_anti hk h))
    have hn : 1 ≤ n := by omega
    have hΛ := t.formation.confinedRelics.1 n le_rfl hn
    have hd := (C.cells k (hk.le.trans t.label.ord_le)).dinf_centre_add_unit_le b.2 b.1
    have hs : (C.cells k (hk.le.trans t.label.ord_le)).side ≤ (C.r n t.label.ord_le).side :=
      Nat.le_of_dvd (C.r n t.label.ord_le).side_pos
        ((Scales.cells_side_dvd_cells _ t.label.ord_le hk.le).trans (C.cells_side_dvd_r _))
    have hboth : (C.cells k (hk.le.trans t.label.ord_le)).centre b.2 ∈ (C.pi n t.label.ord_le).unionSites X.1 ∧
        (C.cells k (hk.le.trans t.label.ord_le)).centre (b.2 + unit _ b.1) ∈ (C.pi n t.label.ord_le).unionSites X.1 := by
      rcases Scales.mem_bondsMeeting.1 hb2 with h | h
      · exact ⟨h, Label.mem_component_of_dinf_le hΛ X.2 h (hZ _ h2) ((dinf_comm _ _).trans_le (hd.trans hs))⟩
      · exact ⟨Label.mem_component_of_dinf_le hΛ X.2 h (hZ _ h1) (hd.trans hs), h⟩
    exact (hf.data_congr X x x' hx k hk b (mem_sdiff.2 ⟨hboth.1, h1⟩) (mem_sdiff.2 ⟨hboth.2, h2⟩)).symm
  · rw [hf.data_self, hf.data_self]
    by_cases hbH : b ∈ t.haarBonds
    · rw [f.toBlock_eq, f.toBlock_eq, GField.glue_of_mem hbH, GField.glue_of_mem hbH]
      have hside : (C.cells k t.label.ord_le).side ≤ (C.r k t.label.ord_le).side := Nat.le_of_dvd (C.r k t.label.ord_le).side_pos (C.cells_side_dvd_r _)
      have hd := (C.cells k t.label.ord_le).dinf_centre_add_unit_le b.2 b.1
      refine (hx₀ b hbH (Scales.mem_bondsWithin.2 ?_)).symm
      rcases Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2 with h | h
      · exact ⟨Label.mem_componentNbhd_of_dinf_le ⟨_, h, by simp⟩, Label.mem_componentNbhd_of_dinf_le ⟨_, h, (dinf_comm _ _).trans_le (hd.trans hside)⟩⟩
      · exact ⟨Label.mem_componentNbhd_of_dinf_le ⟨_, h, hd.trans hside⟩, Label.mem_componentNbhd_of_dinf_le ⟨_, h, by simp⟩⟩
    · exact (f.toBlock_eq_of_mem_componentBonds X hx (mem_sdiff.2 ⟨(mem_inter.1 hb).2, hbH⟩)).symm

/-- **The density under the integral of the factor of a component reads the fields of the component and the Haar distributed field near it only.** -/
theorem massDensity_congr_near {c : DensityConstants C G} {Sp : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ}
    (hL : 28 ≤ C.L) (hf : f.StateLocal) (X : t.label.largeComponents) {x x' : t.Field}
    (hx : ∀ b (hb : b ∈ t.haarBonds), b ∈ C.bondsWithin n t.label.ord_le (t.label.componentNbhd X.1 1) → (f.split x).1 ⟨b, hb⟩ = (f.split x').1 ⟨b, hb⟩) (ψ : f.Φ X) :
    t.massDensity c Sp f heM₁ a g X x ψ = t.massDensity c Sp f heM₁ a g X x' ψ := by
  have hside : 2 * ((C.L + 4) * (C.M₂ * C.R n * C.L ^ n)) ≤ (C.r n t.label.ord_le).side := by
    have h1 : C.L ^ 2 * C.M₂ ≤ C.M := by
      change C.L ^ 2 * C.L ^ C.eM₂ ≤ C.L ^ C.eM
      rw [← pow_add]
      exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    have h2 : 2 * (C.L + 4) * C.M₂ ≤ C.M := by
      refine (Nat.mul_le_mul_right _ ?_).trans h1
      nlinarith only [hL]
    rw [C.r_side]
    calc 2 * ((C.L + 4) * (C.M₂ * C.R n * C.L ^ n)) = 2 * (C.L + 4) * C.M₂ * (C.R n * C.L ^ n) := by ring
      _ ≤ C.M * (C.R n * C.L ^ n) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have hdata : t.label.IsComponentData X.1 (t.data (f.replace X x ψ)) (t.data (f.replace X x' ψ)) :=
    isComponentData_of_split_eq hf X (fun b hb h ↦ by simpa using hx b hb h) (by simp)
  have htest : c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd X.1) (t.toBlock (f.replace X x ψ)) =
      c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd X.1) (t.toBlock (f.replace X x' ψ)) := by
    unfold HistoryTests.regionTest
    split_ifs
    · rfl
    refine c.historyTests.cubeTest.testProduct_congr _ _ fun e he b hb ↦ ?_
    have h1 := (mem_inter.1 (CubeGrid.mem_inner.1 he ((C.s n t.label.ord_le).centre_mem_sites e))).2
    obtain ⟨y, hy, hd⟩ := Label.mem_testNbhd.1 h1
    have key : ∀ z ∈ cubeSupport C n t.label.ord_le e 4, dinf z y ≤ (C.r n t.label.ord_le).side := fun z hz ↦ by
      have h2 := CubeSystem.dinf_le_of_mem_cubeSupport_four (z := (C.s n t.label.ord_le).centre e) (y := z)
        (by rwa [CubeGrid.cubeOf_centre])
      have h3 := dinf_triangle z ((C.s n t.label.ord_le).centre e) y
      omega
    obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
    exact toBlock_replace_congr X hx ψ (b := b) ⟨y, hy, key _ (mem_pointsIn.1 h2)⟩ ⟨y, hy, key _ (mem_pointsIn.1 h3)⟩
  have hw : f.weight X (t.toBlock (f.replace X x ψ)) ψ = f.weight X (t.toBlock (f.replace X x' ψ)) ψ :=
    f.weight_congr X _ _ ψ fun b hb ↦ by
      obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := hb
      exact toBlock_replace_congr X hx ψ ⟨y, hy, by omega⟩ ⟨z, hz, by omega⟩
  unfold massDensity
  simp only [htest, hw, Label.componentFactorExponent_congr hdata]

/-- The density at two points with the same Haar distributed field. -/
theorem massDensity_congr {c : DensityConstants C G} {Sp : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ} (hL : 28 ≤ C.L) (hf : f.StateLocal) (X : t.label.largeComponents) {x x' : t.Field}
    (hx : (f.split x).1 = (f.split x').1) (ψ : f.Φ X) : t.massDensity c Sp f heM₁ a g X x ψ = t.massDensity c Sp f heM₁ a g X x' ψ :=
  massDensity_congr_near hL hf X (fun _ _ _ ↦ by rw [hx]) ψ

end CoreTerm

end CoreLean.WilsonLoop

end

end
