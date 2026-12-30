module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.CellKernel
public import CoreLean.WilsonLoop.Core.CellTermsSum

/-!
# The translates of the kernel of a cell and the polarisation of the torus

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell", (P): the sum of the translates of the kernel of the cell at the origin by the vectors of the grid `π_j` is the kernel `Π` of the polarisation of the torus up to an exponentially small error.

* `gridVector`: the vectors of the grid as points of `T^{(j)}`.
* `zoneMove_translation`: the permutation of the bonds of the chart by a translation.
* `exists_norm_sum_partialKernel_sub_le`: the sum of the translates against the polarisation.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

/-- The permutation of the bonds of the chart by the translation by `t` moves the base points by `-t`. -/
theorem zoneMove_translation {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) {m : ℕ} [NeZero m] (hm : nn (hS S) S.mT S.k j = m) (t : Site m) (x : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4) :
    zoneMove S Q hj hm (LatticeSymm.translation t) (zoneBond S Q hj x μ) = zoneBond S Q hj (x - t.cast hm.symm) μ := by
  subst hm
  rw [zoneMove, Equiv.trans_apply, Equiv.trans_apply, levelBondEquiv_symm_zoneBond, LatticeSymm.bondPerm_symm_apply, levelBondEquiv_apply]
  have h2 : (LatticeSymm.translation t).invSite x = x - t :=
    (LatticeSymm.translation t).site_injective (((LatticeSymm.translation t).site_invSite x).trans (by rw [LatticeSymm.translation_site, sub_add_cancel]))
  have h3 : (LatticeSymm.translation t).preBond (μ, x) = (μ, x - t) := by
    rw [← h2]
    exact if_pos rfl
  exact congrArg (fun p : Fin 4 × Site _ ↦ zoneBond S Q hj p.2 p.1) h3

variable {C : CubeSystem} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The centre of the cube `u` of `π_j` as a point of `T^{(j)}`. -/
def gridPoint (hn : n + 1 ≤ C.k) (u : (C.pi (n + 1) hn).Idx) : (C.cells (n + 1) hn).Idx :=
  (C.cells (n + 1) hn).cubeOf ((C.pi (n + 1) hn).centre u)

theorem centre_gridPoint (u : (C.pi (n + 1) hn).Idx) : (C.cells (n + 1) hn).centre (gridPoint hn u) = (C.pi (n + 1) hn).centre u :=
  CubeGrid.centre_cubeOf_eq_self_iff.2 fun μ ↦ by
    obtain ⟨t, ht⟩ := C.cells_side_dvd_pi hn
    exact Blocks.IsMul.of_mul (l := t) (ht ▸ CubeGrid.isMul_centre u μ)

/-- **The vectors of the grid `π_j`** as points of `T^{(j)}`, in upstream's index. -/
def gridVector (hn : n + 1 ≤ C.k) (u : (C.pi (n + 1) hn).Idx) : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1)) :=
  Site.cast (C.toScales.cellNum_eq_nn hn) (gridPoint hn u)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The sum of the translates of the kernel of the cell at the origin is the polarisation of the torus up to an exponentially small error** (Core, the proof of `lem:cell-energy`, (P)): `Pc` are the coefficients of the form of the cell at the origin and `Pt` those of the polarisation. -/
theorem exists_norm_sum_partialKernel_sub_le (hG : G.LieInput) (hsimple : SimpleLie hG) [CompactSpace G.carrier] [ConnectedSpace G.carrier] :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k} {P₀ : DerivedConstants P.setting.hG C.L} {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {c : ZoneChart C.seqDom P.setting.pair Set.univ (n + 1) hn} {r' A κ' δ θ : ℝ},
      E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ → K.IsMinimalOrbit hr P.setting.hG → K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn) → 27 ≤ R → C.L ≤ C.L ^ e → P₀.Good → P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → 0 < α₀ → 0 < α₁ →
      HasNearBounds c E.toTermFamily r' A κ' δ → 0 ≤ δ → 0 ≤ θ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ' - θ →
      ∀ {ρ₀ D : ℕ}, (D + 2) * (C.pi (n + 1) hn).side ≤ ρ₀ → 2 * (2 * ((D + 2) * (C.pi (n + 1) hn).side) + 1) < C.size →
      ∀ {Pc Pt : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → ℂ},
        (∀ B₁ B₂, cellSecondForm c E ρ₀ 0 B₁ B₂ = ∑ b, ∑ b', Pc b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) →
        (∀ B₁ B₂, polForm C.seqDom c E.toTermFamily B₁ B₂ = ∑ b, ∑ b', Pt b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) →
        ∀ (μ ν : Fin 4) (x y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))),
          ‖∑ u, partialKernel Pc 0 μ ν (x - gridVector hn u) (y - gridVector hn u) - Pt (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν)‖ ≤ C₂ * (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℝ) ^ 4 * (A * Real.exp (-θ * D)) := by
  classical
  obtain ⟨C₁, hC₁, hsum⟩ := exists_norm_sum_cellSecondForm_sub_polForm_le
  obtain ⟨T, hT, hT0, -⟩ := exists_herm (G.lieCSubmodule hG) (fun X hX ↦ GaugeGroup.conjTranspose_mem_lieC hX) hsimple.2.choose_spec.1 fun h0 ↦ by
    obtain ⟨Y, -, hY⟩ := hsimple.2.choose_spec.2
    exact hY (by rw [h0, zero_mul, mul_zero, sub_zero])
  have htr : 0 < ‖Matrix.trace (T * T.conjTranspose)‖ := norm_pos_iff.2 fun h ↦ hT0 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  refine ⟨C₁ * (‖T‖ ^ 2 / ‖Matrix.trace (T * T.conjTranspose)‖), by positivity, fun {C P n hn P₀ E α₀ α₁ E₀ κ r hr K e he R _ c r' A κ' δ θ} hE H hK hR hLe hP₀ hP hL hα₀ hα₁ h hδ hθ hκ {ρ₀ D} h₁ h₂ {Pc Pt} hPc hPt μ ν x y ↦ ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : G.lieCSubmodule P.setting.hG, Z = ⟨T, hT⟩ := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : G.lieCSubmodule P.setting.hG, Z' = ⟨T.conjTranspose, GaugeGroup.conjTranspose_mem_lieC hT⟩ := ⟨_, rfl⟩
  have ha := h.analyticAt_nearTerm
  have hcell : ∀ u, cellSecondForm c E ρ₀ u (Pi.single (zoneBond C.seqDom P.setting.pair hn x μ) Z) (Pi.single (zoneBond C.seqDom P.setting.pair hn y ν) Z') = partialKernel Pc 0 μ ν (x - gridVector hn u) (y - gridVector hn u) * Matrix.trace (T * T.conjTranspose) := fun u ↦ by
    obtain ⟨m, hm⟩ : ∃ m, m = zoneMove C.seqDom P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (LatticeSymm.translation (gridPoint hn u)) := ⟨_, rfl⟩
    have h3 := hE.cellSecondForm_translate H hK hR hLe hP₀ hP hL hα₀ hα₁ c ha ρ₀ 0 u (centre_gridPoint u) (Pi.single (zoneBond C.seqDom P.setting.pair hn x μ) Z ∘ m.symm) (Pi.single (zoneBond C.seqDom P.setting.pair hn y ν) Z' ∘ m.symm)
    rw [← hm, add_zero] at h3
    have h4 : ∀ B : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG, (B ∘ m.symm) ∘ m = B := fun B ↦ funext fun b ↦ congrArg B (m.symm_apply_apply b)
    have h5 : ∀ (b : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn)) (X : G.lieCSubmodule P.setting.hG), (Pi.single b X : LBond (zoneT C.seqDom P.setting.pair Set.univ (n + 1) hn) → G.lieCSubmodule P.setting.hG) ∘ m.symm = Pi.single (m b) X := fun b X ↦ by
      funext b'
      by_cases hb : b' = m b
      · rw [hb, Function.comp_apply, m.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Function.comp_apply, Pi.single_eq_of_ne hb, Pi.single_eq_of_ne fun h' ↦ hb (m.symm_apply_eq.1 h')]
    have h6 : ∀ (z : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))) (κ₀ : Fin 4), m (zoneBond C.seqDom P.setting.pair hn z κ₀) = zoneBond C.seqDom P.setting.pair hn (z - gridVector hn u) κ₀ := fun z κ₀ ↦ by
      rw [hm]
      exact zoneMove_translation P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm (gridPoint hn u) z κ₀
    rw [h4, h4, h5, h5, hPc, sum_sum_mul_trace_single, h6, h6, hZ, hZ'] at h3
    rw [hZ, hZ', h3]
    exact (congrArg₂ (fun a b ↦ Pc (zoneBond C.seqDom P.setting.pair hn a μ) (zoneBond C.seqDom P.setting.pair hn b ν) * Matrix.trace (T * T.conjTranspose)) (add_zero (x - gridVector hn u)) (add_zero (y - gridVector hn u))).symm
  have h6 := hsum h hδ hθ hκ h₁ h₂ (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν) Z Z'
  have hn' : ‖Z'‖ = ‖T‖ := by rw [hZ']; exact Matrix.l2_opNorm_conjTranspose T
  have hn1 : ‖Z‖ = ‖T‖ := by rw [hZ]; rfl
  rw [sum_congr rfl fun u _ ↦ hcell u, ← sum_mul, hPt, sum_sum_mul_trace_single, hn', hn1, hZ, hZ', ← sub_mul, norm_mul] at h6
  refine ((le_div_iff₀ htr).2 h6).trans_eq ?_
  ring

end CoreLean.WilsonLoop

end
