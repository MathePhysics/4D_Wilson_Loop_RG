module

public import CoreLean.UnitLatticeIVIsoPairs

@[expose] public section

/-! # `thm:unit-lattice`(iv), Covariance

BALABAN_CORE.tex, l. 7869. At the pairs of (iii), the kernel of the form and the covariance are covariant (a) under the
gauge transformations with values in `G` (`unit_lattice_iv_gauge`) and (b) under the isometries of the torus mapping
`T^{(n+1)}` onto itself and preserving the domains (`unit_lattice_iv_iso_of`, whose hypotheses hold at the pairs: the
cone conditions of the Landau side, `pair_cone_iso` with `Ω_D = 𝕋`; the conditions at the bonds of `𝖼(𝒪)`,
`pair_bondIso_top`; the values in `G^c`, `pair_layer_mem`; the agreement of `Mⁿ(rW)` and `r_nMⁿ(W)` where the unit side
reads them, `unitAgree_of_cones`; the isometry data of the old sequence, `isoData_old`). This is
`UnitLatticeIVStatement` (`unit_lattice_iv`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  RetainedGauge AxialReference

variable {N : ℕ}

/-- **`thm:unit-lattice`(iv)**: the constants are the largest (`M₁`, `R₁`, `ϱ`) and the smallest (`a`) of those of
(a) (`unit_lattice_iv_gauge`), of the cone conditions (`pair_cone_iso`), of the values in `G^c` (`pair_layer_mem`), and
of the conditions at `𝖼(𝒪)` (`pair_bondIso_top`), with `M₁ ≥ L²` so that `m_M ≥ 2` (`hn_of_mM`). -/
theorem unit_lattice_iv [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) :
    UnitLatticeIVStatement hG := by
  intro R₀ _
  classical
  have hh : 1 ≤ hS R₀ := by have := R₀.three_le_L; have := L_eq R₀; omega
  obtain ⟨M₁g, R₁g, ϱg, ag, hag, hGauge⟩ := unit_lattice_iv_gauge hG hGc hconn hN R₀
  obtain ⟨M₁c, R₁c, ϱc, ac, hac, hCone⟩ := pair_cone_iso hG hGc hconn R₀
  obtain ⟨am, ham, hMem⟩ := pair_layer_mem hG hGc hconn (hS R₀) hh
  obtain ⟨cb, hcb, hTop⟩ := pair_bondIso_top hG hGc hN (hS R₀) hh
  refine ⟨max (max M₁g M₁c) (R₀.L ^ 2), max (max R₁g R₁c) 1, max ϱg ϱc, min (min ag ac) (min am cb),
    lt_min (lt_min hag hac) (lt_min ham hcb), ?_⟩
  intro S n hSL hn hMM hRM6 hϱ _ ΩD hWide _ _ U α₀ hα₀ hU hMα p hp W
  -- the numerics of the step
  have hLpos : 0 < S.L := S.Lpos
  have hL3 : 3 ≤ S.L := S.three_le_L
  have hMg : M₁g ≤ S.L ^ S.mM := ((le_max_left _ _).trans (le_max_left _ _)).trans hMM
  have hMc : M₁c ≤ S.L ^ S.mM := ((le_max_right _ _).trans (le_max_left _ _)).trans hMM
  have hM2 : S.L ^ 2 ≤ S.L ^ S.mM := by rw [hSL]; exact (le_max_right _ _).trans (hSL ▸ hMM)
  have hm : 2 ≤ S.mM := (Nat.pow_le_pow_iff_right (by omega)).1 hM2
  have hMpos : 1 ≤ max (max M₁g M₁c) (R₀.L ^ 2) := le_trans (Nat.one_le_pow _ _ R₀.Lpos) (le_max_right _ _)
  have hR6 : ∀ {R M : ℕ}, R ≤ max (max R₁g R₁c) 1 → M ≤ max (max M₁g M₁c) (R₀.L ^ 2) →
      6 * S.L * R * M ≤ S.R * S.L ^ S.mM :=
    fun hR hM' => le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hM') hRM6
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have := hR6 (le_max_right _ _) hMpos
    omega
  have hϱg : ϱg ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have hϱc : ϱc ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_right _ _).trans hϱ
  have hag' : min (min ag ac) (min am cb) ≤ ag := (min_le_left _ _).trans (min_le_left _ _)
  have hac' : min (min ag ac) (min am cb) ≤ ac := (min_le_left _ _).trans (min_le_right _ _)
  have ham' : min (min ag ac) (min am cb) ≤ am := (min_le_right _ _).trans (min_le_left _ _)
  have hcb' : min (min ag ac) (min am cb) ≤ cb := (min_le_right _ _).trans (min_le_right _ _)
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ min (min ag ac) (min am cb) := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hhS : hS S = hS R₀ := by simp only [hS, hSL]
  refine ⟨fun u huG Λ => hGauge S n hSL hn hMg (hR6 ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _))) hϱg ΩD hWide U α₀ hα₀ hU (hMα.trans hag') p
    (pairDomain_mono hG hag' hp) u huG Λ, ?_⟩
  -- (b): the hypotheses of `unit_lattice_iv_iso_of` at the pair
  intro ri hΩ hΩD Λ
  have hn1 : n + 1 ≤ S.k := hn
  have hdims : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := fun l => by
    have := SFBounds.hn_of_mM S hm l; omega
  have hd := isoData_old S hn1 ri.P ri.t_mem hΩ
  -- the cone conditions of the Landau side, with `Ω_D = 𝕋` so that the configuration is `W`
  have hc := hCone S n hSL hMc (hR6 ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))) hϱc Set.univ (Or.inl rfl) U α₀ hα₀ hU hMα hac' p hp ri.P
    (fun j => RetainedSmallField.SignedPerm.levelTrans S j ri.t)
  have hT : ∀ X : Fin 4 → Site (SequenceAverages.N0 (oldSeq S n)) → Matrix (Fin N) (Fin N) ℂ, SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) X = X :=
    fun X => SFBounds.truncD_univ _ X
  simp only [hT] at hc
  -- the values in `G^c` and the conditions at `𝖼(𝒪)`
  obtain ⟨hWmem, hMmem⟩ := hMem S n hhS hRM4 U α₀ hα₀.le hU hα₀a ham' p hp
  have hTop' := fun c (hc' : c ∈ cO S n) => hTop S hhS hn hRM4 hU hα₀.le (hα₀a.trans hcb') hp hcb' c hc' ri.P
    (RetainedSmallField.SignedPerm.levelTrans S n ri.t)
  have hV : ∀ b ∈ bStarO S n, Vq (hS S) S.mT S.k W n b.1 b.2 ∈ G.complexified := fun b hb =>
    vq_mem_of_mLB S hn.le W hMmem b.1 b.2 (hb.1.imp (fun h => S.Ω_succ n h) (fun h => S.Ω_succ n h))
  have hA := unitAgree_of_cones S hn1 hRM4 hdims ri.P ri.t_mem hΩ W hc.2
  exact ri.P.unit_lattice_iv_iso_of hG S n hn1 (t := ri.t) ri.t_mem hΩ hd ΩD hΩD W hMmem
    (ri.P.seqIso_of_cones (oldSeq S n) hd W hdims hc.2 hc.1)
    (ri.P.bseqIso_of_coneIso (oldSeq S n) hd W hdims hc.2) hWmem p.2
    (fun c hc' hf => (hTop' c hc').1.loops_neg hf)
    (fun y hy => ⟨(hTop' ((0 : Fin 4), y) (Or.inl hy.1.1)).1.good0,
      (hTop' ((0 : Fin 4), y) (Or.inl hy.1.1)).1.good0'⟩)
    hV hA Λ

end RetainedUnit
end CoreLean

end
