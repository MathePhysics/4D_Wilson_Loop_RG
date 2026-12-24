module

public import CoreLean.LACentres
public import CoreLean.NearActionV
public import CoreLean.LADomMap

@[expose] public section

/-! # The centres of the constituents under a grid map

BALABAN_CORE.tex, `def:constituents` and the proof of `prop:localised-action`(ii): the centre `Ŝ` of a constituent is
the set of the cubes of `π_n` which contain a fine site of its set (`hatCells`). If the fine sites of `Xs'` are the
images of those of `Xs`, and the fine sites within `L^{m_M+n}` of those of `Xs` lie in `X̂`, then `Ŝ'` is the image of
`Ŝ` under `cellMap` (`hatCells_map`): the cube of `π_n` containing a fine site `x` has its centre within `L^{m_M+n}`
of `x` (`fine_near`), so in `X̂`; the image cube contains `τ(x)` (`mem_cell_map`), and a fine site lies in one cube of
`π'_n` only (`cell_unique`).
* `hatCells_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

variable {G : WGrid}

/-- **The centres of the constituents are carried** (see the module documentation). -/
theorem hatCells_map (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hsm : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Xs : Set (Tor (ellT G.T.L G.T.mT))} {Xs' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hfine : G.τ.map '' fineSet G.T Xs = fineSet G.T' Xs')
    (hdeep : ∀ x ∈ fineSet G.T Xs, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs x w ∈ G.X) :
    hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' Xs' = (hatCells G.S G.n G.mw G.hmw G.hC hmn Xs).image G.cellMap := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hs : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hps : piSide (S := G.T') G.S'.mM G.n = piSide (S := G.T') G.S.mM G.n := by rw [hmM]
  have hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  -- the cube of `π_n` containing a fine site of `Xs` has its centre in `X̂`
  have hcen : ∀ x ∈ fineSet G.T Xs, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X := fun x hx c hcL hxc => by
    have h1 : ‖G.T.ef (crd G.T 0 c) - G.T.ef x‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T := by
      rw [latPt_spec G.T hcL, norm_sub_rev]
      have hm := mem_cell.1 hxc
      rw [hs] at hm
      have ha := CoreLean.SequenceAverages.a0_pos G.T
      have hpa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
      linarith only [hm, hpa]
    obtain ⟨e, hw⟩ := fine_near G.T h1
    rw [e]; exact hdeep x hx _ hw
  have hX0 : ∀ x ∈ fineSet G.T Xs, x ∈ G.X := fun x hx => by
    have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; exact hP0
    rwa [GridMaps.ofs_zero] at this
  ext c'
  simp only [hatCells, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hc'L, x', hx'X, hx'c⟩
    have hx'f : x' ∈ fineSet G.T' Xs' := hx'X
    rw [← hfine] at hx'f
    obtain ⟨x, hxf, rfl⟩ := hx'f
    obtain ⟨c, hcL, hxc⟩ := cells_cover (piSide_pos (S := G.T) G.S.mM G.n) (G.T.ef x)
    have hcX := hcen x hxf c hcL hxc
    have himg : G.T'.ef (G.τ.map x) ∈ cell (piSide (S := G.T') G.S.mM G.n) (G.cellMap c) := by
      rw [piSide_corr]; exact (G.mem_cell_map hcL hcX (hX0 x hxf) _).2 hxc
    have hcL' := G.cellMap_lat hvd hdN hdN' hcL hcX
    rw [hps] at hc'L hx'c
    have e := cell_unique hmn'' hc'L hcL' hx'c himg
    exact ⟨c, ⟨hcL, x, hxf, hxc⟩, e.symm⟩
  · rintro ⟨c, ⟨hcL, x, hxf, hxc⟩, rfl⟩
    have hcX := hcen x hxf c hcL hxc
    refine ⟨?_, G.τ.map x, ?_, ?_⟩
    · rw [hps]; exact G.cellMap_lat hvd hdN hdN' hcL hcX
    · show G.τ.map x ∈ fineSet G.T' Xs'
      rw [← hfine]; exact ⟨x, hxf, rfl⟩
    · rw [hps, piSide_corr]; exact (G.mem_cell_map hcL hcX (hX0 x hxf) _).2 hxc

end WGrid
end GridMaps
end CoreLean
