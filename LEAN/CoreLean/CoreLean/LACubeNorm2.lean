module

public import CoreLean.GridVecGreen
public import CoreLean.LANormTransport
public import CoreLean.LACubeNorm
public import CoreLean.LAMinSeqGrid

@[expose] public section

/-! # The norm of a transported form in the settings of corresponding minimal sequences

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis `‖A'‖_{∞,*} ⩽ a₅` of the uniqueness
clause of `thm:critical`(ii) for the transported comparison solution. The settings `A`, `A'` of the charts of
corresponding cubes are the reblockings of the minimal sequences of corresponding sets (`minimal_sc_map`).
* `minimal_spacing_map`: the spacings of the blocks of a site of `X` and of its image agree.
* `fieldNorm_cube_le`: for a form `A₀` vanishing off a set `Y` whose neighbours (`|w|_∞ ⩽ 1`) lie in `X`, the field norm
  at the trivial base of its transport `τ_*A₀` on `Y` (`GridMap.transportF1L`) in `A'` is at most that of `A₀` in `A`:
  the values and the first differences of `τ_*A₀` at a site are those of `A₀` at the corresponding site
  (`GridMap.map_add_unit`; a nonzero difference at `y` has `y` or `y + e_μ` in `τ(Y)`, and then `y = τ(x)` with `x` or
  `x + e_μ` in `Y`), at the same spacing (`valueNorm_transport_gen`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "A" => retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)

/-- **The spacings of the blocks of a site of `X` and of its image agree.** -/
theorem minimal_spacing_map
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    vectorBlockSpacing (A') (G.τ.map x) = vectorBlockSpacing (A) x := by
  have hsc : (A').toDomSeq.sc (G.τ.map x) = (A).toDomSeq.sc x :=
    G.minimal_sc_map P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hx
  unfold vectorBlockSpacing
  rw [hsc]
  have ha : SequenceAverages.a0 (A') = SequenceAverages.a0 (A) := by
    show SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T
    exact a0_eq_real
  have hL : ((A').L : ℝ) = (A).L := by exact_mod_cast (G.hL : G.T'.L = G.T.L)
  rw [ha, hL]

/-- **The field norm of the transported form** (see the module documentation). -/
theorem fieldNorm_cube_le
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (Y : Set (Site (SequenceAverages.N0 G.T)))
    (hY : ∀ x ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ofs x w ∈ G.X)
    (A₀ : Form1 N (SequenceAverages.N0 G.T)) (hA₀ : ∀ μ x, x ∉ Y → A₀ μ x = 0) :
    landauFieldNorm (S := A') (RelativeAverage.oneC : Config N (SequenceAverages.N0 G.T')) (fun _ => 1)
        (G.τ.transportF1L Y A₀) ≤
      landauFieldNorm (S := A) (RelativeAverage.oneC : Config N (SequenceAverages.N0 G.T)) (fun _ => 1) A₀ := by
  set J := G.τ.transportF1L Y A₀ with hJdef
  have h0 : ∀ j, |(0 : Fin 4 → ℤ) j| ≤ 1 := fun j => by simp
  have hYX : ∀ x ∈ Y, x ∈ G.X := fun x hx => by
    have := hY x hx 0 h0
    rwa [ofs_zero] at this
  -- the values of the transport at the image of a site of `X`
  have hJx : ∀ x ∈ G.X, ∀ μ, J (G.τ.σ μ) (G.τ.map x) = A₀ μ x := fun x hx μ => by
    rw [hJdef, GridMap.transportF1L_apply]
    by_cases hxY : x ∈ Y
    · exact G.τ.transportL_map_mem _ hx hxY
    · rw [G.τ.transportL_map_nmem _ hx hxY, hA₀ μ x hxY]
  -- a site where the transport does not vanish is the image of a site of `Y`
  have hJn : ∀ μ y, J μ y ≠ 0 → ∃ x ∈ Y, G.τ.map x = y := fun μ y hy => by
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    by_contra hc
    apply hy
    rw [hJdef, GridMap.transportF1L_apply]
    exact G.τ.transportL_nmem _ fun ⟨x, ⟨hxY, _⟩, hxy⟩ => hc ⟨x, hxY, hxy⟩
  unfold landauFieldNorm
  refine max_le_max ?_ ?_
  · refine valueNorm_transport_gen (T₁ := A) (T₂ := A') (-1) A₀ J fun μ y hy => ?_
    obtain ⟨x, hxY, rfl⟩ := hJn μ y hy
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    exact ⟨μ, x, G.minimal_spacing_map P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX (hYX x hxY), hJx x (hYX x hxY) μ⟩
  · refine valueNorm_transport_gen (T₁ := A) (T₂ := A') (-2) _ _ fun i y hy => ?_
    obtain ⟨i, rfl⟩ : ∃ i₀ : Fin 4 × Fin 4, (G.τ.σ i₀.1, G.τ.σ i₀.2) = i :=
      ⟨(G.τ.σ.symm i.1, G.τ.σ.symm i.2), by simp⟩
    beta_reduce at hy ⊢
    have hs1 : ∀ j, |(Pi.single i.1 (1 : ℤ) : Fin 4 → ℤ) j| ≤ 1 := fun j => by
      by_cases hj : j = i.1
      · subst hj; simp
      · simp [hj]
    have hs1' : ∀ j, |(Pi.single i.1 (-1 : ℤ) : Fin 4 → ℤ) j| ≤ 1 := fun j => by
      by_cases hj : j = i.1
      · subst hj; simp
      · simp [hj]
    -- the difference at the image of a site `x` with `x`, `x + e_μ` in `X`
    have hval : ∀ x, x ∈ G.X → x + unit _ i.1 ∈ G.X →
        Dfw (PairConcrete.aC (A')) (RelativeAverage.oneC : Config N (SequenceAverages.N0 G.T')) (G.τ.σ i.1) (J (G.τ.σ i.2))
            (G.τ.map x) =
          Dfw (PairConcrete.aC (A)) (RelativeAverage.oneC : Config N (SequenceAverages.N0 G.T)) i.1 (A₀ i.2) x :=
      fun x hx hx' => by
        unfold Dfw
        rw [← G.map_add_unitZ hx hx', hJx _ hx' i.2, hJx _ hx i.2]
        have hac : PairConcrete.aC (A') = PairConcrete.aC (A) := G.aC_eq
        rw [hac]
        rfl
    by_cases hex : ∃ x ∈ Y, G.τ.map x = y
    · obtain ⟨x, hxY, rfl⟩ := hex
      have hb1 := hY x hxY _ hs1
      rw [← add_unit_eq_ofs] at hb1
      exact ⟨i, x, G.minimal_spacing_map P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX (hYX x hxY), hval x (hYX x hxY) hb1⟩
    · -- then `y + e_μ` is the image of a site `x'` of `Y`, and `y` that of `x' - e_μ`
      have hy0 : J (G.τ.σ i.2) y = 0 := by
        by_contra h
        exact hex (hJn _ y h)
      have hy1 : J (G.τ.σ i.2) (y + unit _ (G.τ.σ i.1)) ≠ 0 := by
        intro h1
        apply hy
        show (PairConcrete.aC (A'))⁻¹ • (Ad ((RelativeAverage.oneC : Config N (SequenceAverages.N0 G.T')) (G.τ.σ i.1) y)
          (J (G.τ.σ i.2) (y + unit _ (G.τ.σ i.1))) - J (G.τ.σ i.2) y) = 0
        rw [h1, hy0]
        simp [Ad]
      obtain ⟨x', hx'Y, hx'y⟩ := hJn _ _ hy1
      have hbm := hY x' hx'Y _ hs1'
      rw [← sub_unit_eq_ofs] at hbm
      have hxe : x' - unit _ i.1 + unit _ i.1 = x' := sub_add_cancel _ _
      have hyx : G.τ.map (x' - unit _ i.1) = y := by
        have e := G.map_add_unitZ hbm (by rw [hxe]; exact hYX x' hx'Y)
        rw [hxe, hx'y] at e
        exact (site_add_right_cancel e).symm
      refine ⟨i, x' - unit _ i.1, ?_, ?_⟩
      · rw [← hyx]; exact G.minimal_spacing_map P hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hbm
      · rw [← hyx]
        exact hval _ hbm (by rw [hxe]; exact hYX x' hx'Y)

end WGrid
end GridMaps
end CoreLean

end
