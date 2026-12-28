module

public import CoreLean.GridVWTerms
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LASpaceTransport

@[expose] public section

/-! # The norms of the function of a triple under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The norms of `prop:triple-set` are suprema over the
sites (or the rows) of values weighted by the spacing `a₀L^{sc(x)}` of the block of the site (or the spacing `a_j` of
the row). The grid map keeps the scales of the sites of `X` (`sc_X`), `a₀` (`a0_eq`), and the scales of the bonds of
the layers. So a function on the second torus whose nonzero values are the values of a function on the first at
corresponding sites has at most its norm (`valueNorm_transport_le`); this gives the norms `u[·]` of the transported
supported forms (`u_spaceMap_le`), their field norms where the configurations agree on the boxes of the radius `1` about
the sites of `𝐞⁻¹Z` (`fieldNorm_spaceMap_le`: the differences `D_{𝐔,μ}` of a supported form read the form at `x` and
`x + e_μ` and the link at `(x, μ)`), and the layer norm of the transported rows (`layerNorm_zRowMap_le`); the transported
rows take the values of the rows (`zRowMap_lieC`).
* `spaceMap_apply_X`, `valueNorm_transport_le`, `u_spaceMap_le`, `fieldNorm_spaceMap_le`, `layerNorm_zRowMap_le`,
  `zRowMap_lieC`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}
  {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

/-- The transported form at the image of any site of `X`. -/
lemma spaceMap_apply_X (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) (μ : Fin 4)
    {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) :
    (spaceMap hG hZX hZZ A).val (G.τ.σ μ) (G.τ.map z) = A.val μ z := by
  by_cases hzZ : z ∈ G.T.ef ⁻¹' Z
  · exact spaceMap_apply hG hZX hZZ A μ hzZ
  · rw [spaceMap_val]
    refine (congrFun (GridMap.transportF1_apply G.τ (G.T.ef ⁻¹' Z) A.val μ) (G.τ.map z)).trans ?_
    rw [G.τ.transportL_map_nmem _ hz hzZ]
    exact (WalkLocal.space_val_eq_zero (S := G.T) hG A (fun h => hzZ h.1)).symm

/-- `a₀` of the two settings. -/
lemma a0_eq_real : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := Complex.ofReal_injective G.a0_eq

/-- The spacing of the block of a site of `X` is that of its image. -/
lemma spacing_map {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ G.X) :
    vectorBlockSpacing G.T' (G.τ.map z) = vectorBlockSpacing G.T z := by
  unfold vectorBlockSpacing
  rw [G.sc_X hz, a0_eq_real]
  have hL : (G.T'.L : ℝ) = G.T.L := by exact_mod_cast (G.hL : G.T'.L = G.T.L)
  rw [hL]

/-- **The weighted supremum of a function carried from the first torus** is at most that of the function. -/
lemma valueNorm_transport_le {ι : Type*} [Finite ι] (σ : ℝ) (f : ι → Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ i y, f' i y ≠ 0 → ∃ i', ∃ x ∈ G.X, G.τ.map x = y ∧ f' i y = f i' x) :
    landauValueNorm (S := G.T') (fun _ => 1) σ f' ≤ landauValueNorm (S := G.T) (fun _ => 1) σ f := by
  classical
  have hι : Nonempty ι ∨ IsEmpty ι := (isEmpty_or_nonempty ι).symm
  set P := {t | ∃ i x, t = landauSiteWeight (S := G.T) (fun _ => 1) x * vectorBlockSpacing G.T x ^ (-σ) * ‖f i x‖}
  have hfin : P.Finite := by
    have : P = Set.range (fun p : ι × Site (SequenceAverages.N0 G.T) =>
        landauSiteWeight (S := G.T) (fun _ => 1) p.2 * vectorBlockSpacing G.T p.2 ^ (-σ) * ‖f p.1 p.2‖) := by
      ext t; constructor
      · rintro ⟨i, x, rfl⟩; exact ⟨(i, x), rfl⟩
      · rintro ⟨⟨i, x⟩, rfl⟩; exact ⟨i, x, rfl⟩
    rw [this]; exact Set.finite_range _
  have hbdd : BddAbove P := hfin.bddAbove
  have hnn : ∀ t ∈ P, 0 ≤ t := by
    rintro t ⟨i, x, rfl⟩
    have := vectorBlockSpacing_pos G.T x
    show 0 ≤ (1 : ℝ) * _ * _
    positivity
  unfold landauValueNorm
  rcases hι with hne | hem
  · obtain ⟨i₀⟩ := hne
    have hP : (landauSiteWeight (S := G.T) (fun _ => 1) 0 * vectorBlockSpacing G.T 0 ^ (-σ) * ‖f i₀ 0‖) ∈ P :=
      ⟨i₀, 0, rfl⟩
    refine csSup_le ⟨_, i₀, 0, rfl⟩ ?_
    rintro t ⟨i, y, rfl⟩
    by_cases hy : f' i y = 0
    · rw [hy, norm_zero, mul_zero]
      exact (hnn _ hP).trans (le_csSup hbdd hP)
    · obtain ⟨i', x, hxX, rfl, hval⟩ := h i y hy
      refine le_csSup hbdd ⟨i', x, ?_⟩
      rw [hval, spacing_map hxX]
      rfl
  · have h1 : {t | ∃ i y, t = landauSiteWeight (S := G.T') (fun _ => 1) y * vectorBlockSpacing G.T' y ^ (-σ) *
        ‖f' i y‖} = ∅ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact hem.false i
    rw [h1, Real.sSup_empty]
    exact Real.sSup_nonneg fun t ht => hnn t ht

/-- **`u[·]` of the transported supported form.** -/
lemma u_spaceMap_le (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) :
    landauValueNorm (S := G.T') (fun _ => 1) (-1) (spaceMap hG hZX hZZ A).val ≤
      landauValueNorm (S := G.T) (fun _ => 1) (-1) A.val := by
  classical
  refine valueNorm_transport_le (-1) A.val (spaceMap hG hZX hZZ A).val fun μ' y hy => ?_
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    exact ⟨μ, x, hxX, rfl, spaceMap_apply hG hZX hZZ A μ hxZ⟩
  · exact absurd (spaceMap_apply_nmem hG hZX hZZ A (G.τ.σ μ) hex) hy

/-- **The field norm of the transported supported form**, for configurations which agree on the boxes of the radius
`1` about the sites of `𝐞⁻¹Z`. -/
lemma fieldNorm_spaceMap_le (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')}
    (hbox : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) →
      ofs x w ∈ G.X ∧ ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs x w)) = V μ (ofs x w))
    (A : retainedTripleFineSpace (S := G.T) hG Z) :
    landauFieldNorm (S := G.T') V' (fun _ => 1) (spaceMap hG hZX hZZ A).val ≤
      landauFieldNorm (S := G.T) V (fun _ => 1) A.val := by
  classical
  unfold landauFieldNorm
  refine max_le_max (u_spaceMap_le hG hZX hZZ A) ?_
  refine valueNorm_transport_le (-2) _ _ fun i y hy => ?_
  obtain ⟨μ', ν'⟩ := i
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
  -- a nonzero difference sits at a site `y` with `y` or `y + e_μ` an image of a site of `𝐞⁻¹Z`
  have hsm := G.single_smallN μ
  have hsm' : ∀ j, 2 * |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) j| < (SequenceAverages.N0 G.T : ℤ) ∧
      2 * |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) j| < (SequenceAverages.N0 G.T' : ℤ) := fun j => by
    have h := G.two_lt_N0
    have h1 : |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) j| ≤ 1 := by
      by_cases hj : j = μ
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    constructor <;> omega
  have hs1 : ∀ j, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) j| ≤ 1 := fun j => by
    by_cases hj : j = μ
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  have hs1' : ∀ j, |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) j| ≤ 1 := fun j => by
    by_cases hj : j = μ
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  have h0 : ∀ j, |(0 : Fin 4 → ℤ) j| ≤ 1 := fun j => by simp
  -- the value at the image of a site `x` with `x`, `x + e_μ` in `X` and the link agreeing
  have hval : ∀ x, x ∈ G.X → x + unit _ μ ∈ G.X → V' (G.τ.σ μ) (G.τ.map x) = V μ x →
      Dfw (PairConcrete.aC G.T') V' (G.τ.σ μ) ((spaceMap hG hZX hZZ A).val (G.τ.σ ν)) (G.τ.map x) =
        Dfw (PairConcrete.aC G.T) V μ (A.val ν) x := fun x hx hx' hV => by
    unfold Dfw
    rw [← G.map_add_unitZ hx hx', spaceMap_apply_X hG hZX hZZ A _ hx', spaceMap_apply_X hG hZX hZZ A _ hx, hV,
      G.aC_eq]
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    have hb1 := hbox x hxZ _ hs1
    have hb0 := hbox x hxZ 0 h0
    rw [ofs_zero] at hb0
    rw [← add_unit_eq_ofs] at hb1
    exact ⟨(μ, ν), x, hxX, rfl, hval x hxX hb1.1 (hb0.2 μ)⟩
  · -- then `y + e_μ` is the image of a site `x'` of `𝐞⁻¹Z`, and `y` that of `x' - e_μ`
    have hy0 : (spaceMap hG hZX hZZ A).val (G.τ.σ ν) y = 0 := spaceMap_apply_nmem hG hZX hZZ A (G.τ.σ ν) hex
    have hy1 : (spaceMap hG hZX hZZ A).val (G.τ.σ ν) (y + unit _ (G.τ.σ μ)) ≠ 0 := by
      intro h1
      apply hy
      show (PairConcrete.aC G.T')⁻¹ • (Ad (V' (G.τ.σ μ) y) ((spaceMap hG hZX hZZ A).val (G.τ.σ ν) (y + unit _ (G.τ.σ μ))) -
        (spaceMap hG hZX hZZ A).val (G.τ.σ ν) y) = 0
      rw [h1, hy0]
      simp [Ad]
    have hex1 : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y + unit _ (G.τ.σ μ) := by
      by_contra hc
      exact hy1 (spaceMap_apply_nmem hG hZX hZZ A (G.τ.σ ν) hc)
    obtain ⟨x', ⟨hx'Z, hx'X⟩, hx'y⟩ := hex1
    have hbm := hbox x' hx'Z _ hs1'
    rw [← sub_unit_eq_ofs] at hbm
    have hxe : x' - unit _ μ + unit _ μ = x' := sub_add_cancel _ _
    have hyx : G.τ.map (x' - unit _ μ) = y := by
      have e := G.map_add_unitZ hbm.1 (by rw [hxe]; exact hx'X)
      rw [hxe, hx'y] at e
      exact (add_right_cancel e).symm
    refine ⟨(μ, ν), x' - unit _ μ, hbm.1, hyx, ?_⟩
    rw [← hyx]
    exact hval _ hbm.1 (by rw [hxe]; exact hx'X) (hbm.2 μ)

/-- **The layer norm of the transported rows.** -/
lemma layerNorm_zRowMap_le (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    retainedTripleSetLayerNorm (S := G.T') Z' (fun _ => 1) (zRowMap (Z' := Z') ν) ≤
      retainedTripleSetLayerNorm (S := G.T) Z (fun _ => 1) ν := by
  classical
  set P := {t | ∃ c : retainedTripleSetRows (S := G.T) Z,
    t = retainedAverageLayerWeight (S := G.T) (fun _ => 1) (-1) c.val * ‖ν c‖}
  have hfin : P.Finite := by
    have : P = Set.range (fun c : retainedTripleSetRows (S := G.T) Z =>
        retainedAverageLayerWeight (S := G.T) (fun _ => 1) (-1) c.val * ‖ν c‖) := by
      ext t; constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
    rw [this]; exact Set.finite_range _
  unfold retainedTripleSetLayerNorm
  by_cases hne : Nonempty (retainedTripleSetRows (S := G.T') Z')
  · obtain ⟨c₀'⟩ := hne
    refine csSup_le ⟨_, c₀', rfl⟩ ?_
    rintro t ⟨c', rfl⟩
    obtain ⟨c, hc⟩ := rows_surj hZX hZZ c'
    refine le_csSup hfin.bddAbove ⟨c, ?_⟩
    rw [zRowMap_apply hZX ν c c' hc]
    unfold retainedAverageLayerWeight
    rw [← hc, G.ac_lbMap]
  · have h1 : {t | ∃ c' : retainedTripleSetRows (S := G.T') Z',
        t = retainedAverageLayerWeight (S := G.T') (fun _ => 1) (-1) c'.val * ‖zRowMap (Z' := Z') ν c'‖} = ∅ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨c', -⟩; exact hne ⟨c'⟩
    rw [h1, Real.sSup_empty]
    refine Real.sSup_nonneg fun t ht => ?_
    obtain ⟨c, rfl⟩ := ht
    unfold retainedAverageLayerWeight
    have := c.val.ac_pos
    positivity

/-- **The transported rows take the values of the rows.** -/
lemma zRowMap_lieC (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) (hν : ∀ c, ν c ∈ GG.lieC) :
    ∀ c', zRowMap (Z' := Z') ν c' ∈ GG.lieC := fun c' => by
  obtain ⟨c, hc⟩ := rows_surj hZX hZZ c'
  rw [zRowMap_apply hZX ν c c' hc]
  exact hν c

end WGrid
end GridMaps
end CoreLean
