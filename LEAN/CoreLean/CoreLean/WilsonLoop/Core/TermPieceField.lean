module

public import CoreLean.WilsonLoop.Core.ChainDomainStages
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.PieceLinking

/-!
# Deleting components of the active cubes

Core, `lem:term-pieces`(ii), (iii). On a separated component the field is computed with
that component alone. Components without a source have zero field, and components missing the
domain on which the minimiser reads the field may also be dropped.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies Cubes

namespace Cubes

variable {m : ℕ} [NeZero m] {S J T Q : Finset (Fin 4 → ZMod m)}

/-- A restriction of the parameters keeps whole components of `S ∪ J` and either keeps
all sources or reaches every cube read on `T` (Core, `lem:term-pieces`(ii)). -/
def IsPieceMask (S J T Q : Finset (Fin 4 → ZMod m)) : Prop :=
  ∃ K : Finset (Fin 4 → ZMod m), (∀ i ∈ S, i ∈ Q ↔ i ∈ K) ∧
    (∀ i ∈ K, ∀ j ∈ S ∪ J, (wallGraph (ZMod m)).Adj i j → j ∈ K) ∧
    (J ⊆ K ∨ (S ∪ J) ∩ T ⊆ K)

private theorem adj_mem_touchingPart {α : Type*} [DecidableEq α] {Γ : SimpleGraph α}
    {M B : Finset α} {i j : α} (hi : i ∈ Γ.touchingPart M B) (hj : j ∈ M) (h : Γ.Adj i j) :
    j ∈ Γ.touchingPart M B := by
  obtain ⟨hi, hB⟩ := SimpleGraph.mem_touchingPart.1 hi
  obtain ⟨b, hb, hbB⟩ := not_disjoint_iff.1 hB
  exact SimpleGraph.mem_touchingPart.2 ⟨hj, not_disjoint_iff.2 ⟨b,
    SimpleGraph.mem_part_componentsIn.2 ⟨hj, (SimpleGraph.mem_part_componentsIn.1 hb).2.1,
      (h.symm.reachableIn hj hi).trans (SimpleGraph.mem_part_componentsIn.1 hb).2.2⟩, hbB⟩⟩

omit [NeZero m] in
/-- The active components which meet the previous domain, with the centres included. -/
theorem isPieceMask_domain :
    IsPieceMask S J T ((wallGraph (ZMod m)).touchingPart (S ∪ J) T) :=
  ⟨_, fun _ _ ↦ Iff.rfl, fun _ hi _ hj ↦ adj_mem_touchingPart hi hj,
    .inr fun _ h ↦ SimpleGraph.mem_touchingPart_of_mem (mem_inter.1 h).1 (mem_inter.1 h).2⟩

/-- On the way to the sources one stops just before the first cube of `J`. -/
theorem isPieceMask_sources {κ : Type*} [Fintype κ] (J : κ → Finset (Fin 4 → ZMod m)) :
    IsPieceMask S (univ.biUnion J) T ((wallGraph (ZMod m)).touchingPart S (besideSources J)) := by
  refine ⟨(wallGraph (ZMod m)).touchingPart S (besideSources J) ∪ univ.biUnion J,
    fun i hi ↦ ⟨mem_union_left _, fun h ↦ ?_⟩, fun i hi j hj hij ↦ ?_, .inl subset_union_right⟩
  · obtain h | h := mem_union.1 h
    · exact h
    obtain ⟨k, _, hk⟩ := mem_biUnion.1 h
    exact SimpleGraph.mem_touchingPart_of_mem hi (mem_besideSources.2 ⟨k, i, hk, .inl rfl⟩)
  · obtain hj | hj := mem_union.1 hj
    · refine mem_union_left _ ?_
      obtain hi | hi := mem_union.1 hi
      · exact adj_mem_touchingPart hi hj hij
      obtain ⟨k, _, hk⟩ := mem_biUnion.1 hi
      exact SimpleGraph.mem_touchingPart_of_mem hj (mem_besideSources.2 ⟨k, i, hk, .inr hij.symm⟩)
    exact mem_union_right _ hj

end Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {κ : ℝ}

/-- The zero source and zero constraints give the zero solution (Core,
`prop:parameter-field`(vii)). -/
theorem ParameterFamilies.sourceSolution_zero {T : SeqDom} {m n : ℕ}
    {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    (h : E.IsDefinedAt Yc σ s Φ) : E.sourceSolution Yc σ s Φ 0 0 = 0 := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  rw [ParameterFamilies.sourceSolution, ParameterFamilies.force, map_zero, map_zero]
  exact (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.1

namespace DomainSeq

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
  {D : DomainSeq C.toScales e he R} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {F : PairFrame N C.size} {A B S J T Q : Finset (C.pi n hn).Idx}
  {p s : (C.pi n hn).Idx → ℂ}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {𝔧 : Form1 N C.size}

/-- The field with no constraint or source vanishes in every frame. -/
theorem paramCubeSourceField_zero (h : D.IsCubeFieldDefined E A s F B) :
    D.paramCubeSourceField E A s F 0 0 = 0 := by
  have hj : AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (0 : Form1 N C.size)) = 0 := by
    rw [show Form1.cast D.size_eq_N0 (0 : Form1 N C.size) = 0 from map_zero (Form1.castₗ _)]
    funext μ x
    simp [AdF1, Ad]
  have hb : ParameterFamilies.gaugeRow (F.toGauge D)⁻¹
      (0 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) = 0 := by
    funext c
    simp [ParameterFamilies.gaugeRow, Ad]
  rw [paramCubeSourceField, ParameterFamilies.framedSourceSolution, hj, hb,
    ParameterFamilies.sourceSolution_zero h.isDefinedAt]
  funext μ x
  simp [Form1.cast_apply_eq, AdF1, Ad]

omit [NeZero N] in
private theorem pieceMask_cases (h : IsPieceMask S J T Q) (hA : A ⊆ J)
    (hp : ∀ i ∉ S, p i = 0) {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites T) :
    let s := B.piecewise p 0
    let t := B.piecewise (Q.piecewise p 0) 0
    let M := CubeSystem.fieldCubes A s
    let M' := CubeSystem.fieldCubes A t
    (x ∉ (C.pi n hn).unionSites M ∧ x ∉ (C.pi n hn).unionSites M') ∨
    ∃ K ⊆ M, (∀ i ∈ K, ∀ j ∈ M, (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K) ∧
      x ∈ (C.pi n hn).unionSites K ∧
      ((K ⊆ M' ∧ (∀ i ∈ K, ∀ j ∈ M', (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ K) ∧
        CubeSystem.componentParameters A K s = CubeSystem.componentParameters A K t) ∨
        (Disjoint K J ∧ x ∉ (C.pi n hn).unionSites M')) := by
  intro s t M M'
  obtain ⟨L, hQ, hL, hor⟩ := h
  have hs : ∀ i ∉ S, s i = 0 := fun i hi ↦ by simp [s, Finset.piecewise, hp i hi]
  have ht : ∀ i, t i = if i ∈ L then s i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · by_cases hb : i ∈ B <;> simp [t, s, Finset.piecewise, hb, hQ i hi]
    simp [t, s, Finset.piecewise, hp i hi]
  have hM : M ⊆ S ∪ J := by
    refine union_subset (hA.trans subset_union_right) fun i hi ↦ mem_union_left _ ?_
    exact by_contra fun h' ↦ (CubeSystem.mem_parameterCubes.1 hi).2 (hs i h')
  have he : ∀ i, i ∈ M' ↔ i ∈ A ∨ i ∈ M ∧ i ∈ L := by
    intro i
    by_cases h₁ : i ∈ A <;> by_cases h₂ : i ∈ L <;>
      simp [M', M, CubeSystem.fieldCubes, ht, h₁, h₂]
  have hsub : M' ⊆ M := fun i hi ↦ ((he i).1 hi).elim (mem_union_left _) And.left
  by_cases hx' : x ∈ (C.pi n hn).unionSites M
  swap
  · exact .inl ⟨hx', fun h' ↦ hx' (CubeGrid.unionSites_mono hsub h')⟩
  have hc := CubeGrid.mem_unionSites.1 hx'
  by_cases hxl : (C.pi n hn).cubeOf x ∈ L
  · have hsep : ∀ i ∈ M ∩ L, ∀ j ∈ M, (wallGraph (ZMod (C.pi n hn).num)).Adj i j → j ∈ M ∩ L :=
      fun i hi j hj hij ↦ mem_inter.2 ⟨hj, hL i (mem_inter.1 hi).2 j (hM hj) hij⟩
    refine .inr ⟨M ∩ L, inter_subset_left, hsep, CubeGrid.mem_unionSites.2 (mem_inter.2 ⟨hc, hxl⟩),
      .inl ⟨fun i hi ↦ (he i).2 (.inr (mem_inter.1 hi)),
        fun i hi j hj ↦ hsep i hi j (hsub hj), ?_⟩⟩
    funext i
    by_cases hi : i ∈ M ∩ L
    · simp [CubeSystem.componentParameters, hi, ht, (mem_inter.1 hi).2]
    simp [CubeSystem.componentParameters, hi]
  have hJ : J ⊆ L := hor.resolve_right fun h' ↦ hxl (h' (mem_inter.2 ⟨hM hc, CubeGrid.mem_unionSites.1 hx⟩))
  refine .inr ⟨M \ L, sdiff_subset, fun i hi j hj hij ↦ mem_sdiff.2 ⟨hj, fun h' ↦
    (mem_sdiff.1 hi).2 (hL j h' i (hM (mem_sdiff.1 hi).1) hij.symm)⟩,
    CubeGrid.mem_unionSites.2 (mem_sdiff.2 ⟨hc, hxl⟩), .inr ⟨disjoint_left.2
      (fun _ hi hj ↦ (mem_sdiff.1 hi).2 (hJ hj)), fun h' ↦ hxl ?_⟩⟩
  exact ((he _).1 (CubeGrid.mem_unionSites.1 h')).elim (fun h' ↦ hJ (hA h')) And.right

variable {x : Site C.size} (hκ : 0 < κ) (h : IsPieceMask S J T Q) (hA : A ⊆ J)
  (hp : ∀ i ∉ S, p i = 0)
  (hd : D.IsCubeFieldDefined E A (B.piecewise p 0) F B)
  (hd' : D.IsCubeFieldDefined E A (B.piecewise (Q.piecewise p 0) 0) F B)
  (hrow : ∀ c : LBond D.toSeqDom, 𝔟 c ≠ 0 →
    (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites J)
  (hx : x ∈ (C.pi n hn).unionSites T)

include hκ h hA hp hd hd' hrow hx

/-- The field with its value at zero subtracted, after deleting components
(Core, `lem:term-pieces`(ii)). -/
theorem paramCubeField_pieceMask
    (hb : D.IsSmallCubeData E A (B.piecewise p 0) F 16 𝔟)
    (hb' : D.IsSmallCubeData E A (B.piecewise (Q.piecewise p 0) 0) F 1 𝔟)
    (μ : Fin 4) :
    D.paramCubeField E A (B.piecewise p 0) F 𝔟 μ x =
      D.paramCubeField E A (B.piecewise (Q.piecewise p 0) 0) F 𝔟 μ x := by
  obtain ⟨hx₀, hx₁⟩ | ⟨K, hK, hsep, hxK, hcase⟩ := pieceMask_cases (B := B) h hA hp hx
  · rw [paramCubeField_apply_eq_zero hx₀, paramCubeField_apply_eq_zero hx₁]
  obtain ⟨hm, he⟩ := paramCubeField_apply_eq_of_separated hκ hd hK hsep (by norm_num) hb
  rw [he x hxK μ]
  obtain ⟨hK', hsep', hparams⟩ | ⟨hjK, hx'⟩ := hcase
  · rw [(paramCubeField_apply_eq_of_separated hκ hd' hK' hsep' le_rfl hb').2 x hxK μ, hparams]
  have hc := hd.component hκ hK
  have hsites : (C.pi n hn).unionSites
      (CubeSystem.fieldCubes ∅ (CubeSystem.componentParameters A K (B.piecewise p 0))) =
      (C.pi n hn).unionSites K := by
    rw [CubeSystem.fieldCubes, CubeSystem.parameterCubes_componentParameters hK, empty_union]
  have hz := paramCubeField_eq hc hc (fun _ _ ↦ rfl) (PairFrame.AgreeOn.refl F)
    (fun _ _ ↦ ?_) hm (isSmallCubeData_zero _ _ _ zero_le_one
      (hb.c₁₂_nonneg (by norm_num)))
  · rw [hz, paramCubeField_zero, paramCubeField_apply_eq_zero hx']
    rfl
  · rename_i c hc'
    rw [hsites] at hc'
    exact by_contra fun hne ↦ disjoint_left.1 hjK (CubeGrid.mem_unionSites.1 hc')
      (CubeGrid.mem_unionSites.1 (hrow c hne))

/-- The third field, including its source, after deleting components
(Core, `lem:term-pieces`(ii)). -/
theorem paramCubeSourceField_pieceMask
    (hj : ∀ μ y, 𝔧 μ y ≠ 0 → y ∈ (C.pi n hn).unionSites J)
    (hb : D.IsSmallCubeSource E A (B.piecewise p 0) F 16 𝔧 𝔟)
    (hb' : D.IsSmallCubeSource E A (B.piecewise (Q.piecewise p 0) 0) F 1 𝔧 𝔟)
    (μ : Fin 4) :
    D.paramCubeSourceField E A (B.piecewise p 0) F 𝔧 𝔟 μ x =
      D.paramCubeSourceField E A (B.piecewise (Q.piecewise p 0) 0) F 𝔧 𝔟 μ x := by
  obtain ⟨hx₀, hx₁⟩ | ⟨K, hK, hsep, hxK, hcase⟩ := pieceMask_cases (B := B) h hA hp hx
  · rw [paramCubeSourceField_apply_eq_zero hx₀, paramCubeSourceField_apply_eq_zero hx₁]
  obtain ⟨hm, he⟩ := paramCubeSourceField_apply_eq_of_separated hκ hd hK hsep (by norm_num) hb
  rw [he x hxK μ]
  obtain ⟨hK', hsep', hparams⟩ | ⟨hjK, hx'⟩ := hcase
  · rw [(paramCubeSourceField_apply_eq_of_separated hκ hd' hK' hsep' le_rfl hb').2 x hxK μ, hparams]
  have hc := hd.component hκ hK
  have hsites : (C.pi n hn).unionSites
      (CubeSystem.fieldCubes ∅ (CubeSystem.componentParameters A K (B.piecewise p 0))) =
      (C.pi n hn).unionSites K := by
    rw [CubeSystem.fieldCubes, CubeSystem.parameterCubes_componentParameters hK, empty_union]
  have hz := paramCubeSourceField_eq hc hc (fun _ _ ↦ rfl) (PairFrame.AgreeOn.refl F)
    (fun _ _ _ ↦ ?_) (fun _ _ ↦ ?_) hm (isSmallCubeSource_zero _ _ _ zero_le_one
      (hb.c₁₂_nonneg (by norm_num)))
  · rw [hz, paramCubeSourceField_zero hc, paramCubeSourceField_apply_eq_zero hx']
    rfl
  · rename_i ν y hy
    rw [hsites] at hy
    exact by_contra fun hne ↦ disjoint_left.1 hjK (CubeGrid.mem_unionSites.1 hy)
      (CubeGrid.mem_unionSites.1 (hj ν y hne))
  · rename_i c hc'
    rw [hsites] at hc'
    exact by_contra fun hne ↦ disjoint_left.1 hjK (CubeGrid.mem_unionSites.1 hc')
      (CubeGrid.mem_unionSites.1 (hrow c hne))

end DomainSeq

end CoreLean.WilsonLoop

end

