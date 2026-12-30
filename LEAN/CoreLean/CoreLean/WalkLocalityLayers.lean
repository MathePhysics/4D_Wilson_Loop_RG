module

public import CoreLean.WalkLocalityFams

@[expose] public section

/-! # `lem:walk-locality-layers`: the terms of a walk through the layers

Two step settings with the old sequences `{Ω_i}_{i ≤ n}`, `{Ω'_i}_{i ≤ n}`, the regions `𝒪`, `𝒪'`, and a grid map `τ̂` of
a set `X̂` which maps `Ω_i ∩ X̂` onto `Ω'_i ∩ τ̂(X̂)` for `i ≤ n` (`LayersCorr`) and `𝒪 ∩ X̂` onto `𝒪' ∩ τ̂(X̂)`, the
Dirichlet domains `Ω_D`, `Ω'_D` being wide and `Ω_D ∩ X̂` being mapped onto `Ω'_D ∩ τ̂(X̂)`. On a set `X` whose points have their boxes of the radius `2(R_W + 12)M_wa_n` in `X̂`
the bundled setting `ofLayers` is formed (`WGrid.ofCorr` with the restriction of `τ̂` to `X`): the partition of unity
corresponds at the points of `X` (step (a) of the proof: a cube at a point of `X` has a side at most `2M_wa_n` and lies
in `X̂`, `hWDir_map_near` on `X̂`), and a bond of the layers with its first end in `X` has both ends in `X̂`, where the
domains correspond, so that it is carried to a bond of the layers and back (`GridMap.isLayerBond_map`); the bonds which
come from `𝖻(𝒪)` with their first end in `X` are carried both ways for the same reason (`WGrid.hbO_of_ext`). The
transports `famTransport_*` of the grid sections are proved for every bundled setting and for the cubes of all the
layers, so the theorems of `WalkLocalityFams` give the conclusion of `lem:walk-locality` at `ofLayers` for the walks
with `X⁺(ω) ⊂ X`, the family `𝒦` of `lem:unit-form-walks` by `walkLocality_ufwK_bO` with the correspondence of the
bonds of `𝖻(𝒪)` in the place of `X ⊂ 𝒪` (`WGrid.ofLayers_spec`). The hypothesis on the sets of bonds `S`, `S'` is
used at the bonds with both ends in `X`, a consequence of the lemma's hypothesis at the bonds with both ends in `X̂`.
* `GridMap.isLayerBond_map`, `mem_of_near`, `lbond_scale_le_walk`, `WGrid.ofLayers`, `WGrid.upN_τn_ext`,
  `WGrid.τn_ofs_ext`, `WGrid.stepO_corr_ext`, `WGrid.hbO_of_ext`, `WGrid.ofLayers_spec`. -/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

section Transfer

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **A bond of the layers is carried to a bond of the layers and back** by a grid map under which the domains
correspond, when both ends of the bond lie in its domain. -/
lemma GridMap.isLayerBond_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hcorr : τ.LayersCorr)
    {j : ℕ} {x : Site (SequenceAverages.N0 T)} (μ : Fin 4) (hx : x ∈ X)
    (hxe : ofs x (Pi.single μ ((T.L ^ j : ℕ) : ℤ)) ∈ X)
    (hs : ∀ i, 2 * |(Pi.single μ ((T.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 T : ℤ))
    (hs' : ∀ i, 2 * |(Pi.single μ ((T.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 T' : ℤ))
    (hjM : T.L ^ j ∣ T.L ^ (T.mM + n + 1)) (hjN : T.L ^ j ∣ SequenceAverages.N0 T)
    (hjN' : T.L ^ j ∣ SequenceAverages.N0 T') :
    IsLayerBond T' (j, T'.ef (τ.map x), τ.σ μ) ↔ IsLayerBond T (j, T.ef x, μ) := by
  have e1 : T.ef x + step T j μ = T.ef (ofs x (Pi.single μ ((T.L ^ j : ℕ) : ℤ))) :=
    (ef_ofs_single T rfl x j μ).symm
  have hs1 : (Pi.single μ ((T.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) ∘ τ.σ.symm = Pi.single (τ.σ μ) ((T.L ^ j : ℕ) : ℤ) :=
    single_comp_symm τ.σ μ _
  have e2 : T'.ef (τ.map x) + step T' j (τ.σ μ) = T'.ef (τ.map (ofs x (Pi.single μ ((T.L ^ j : ℕ) : ℤ)))) := by
    rw [τ.map_ofs hx hxe hs hs', hs1]
    exact (ef_ofs_single T' hL (τ.map x) j (τ.σ μ)).symm
  have hTL : T'.ef (τ.map x) ∈ T'.TL j ↔ T.ef x ∈ T.TL j := by
    rw [← inLat_iff T'.Lpos (SequenceAverages.N0_eq T') (τ.map x), ← inLat_iff T.Lpos (SequenceAverages.N0_eq T) x,
      hL]
    exact ⟨fun h => τ.inLat_of_map rfl hjM hjN hjN' hL hx (by rw [hL]; exact h),
      fun h => by have := τ.inLat_map rfl hjM hjN hjN' hL hx h; rwa [hL] at this⟩
  show (j ≤ T'.k ∧ T'.ef (τ.map x) ∈ T'.TL j ∧
      (T'.ef (τ.map x) ∈ T'.Ω j ∨ T'.ef (τ.map x) + step T' j (τ.σ μ) ∈ T'.Ω j) ∧
      T'.ef (τ.map x) ∉ T'.Ω (j + 1) ∧ T'.ef (τ.map x) + step T' j (τ.σ μ) ∉ T'.Ω (j + 1)) ↔
    (j ≤ T.k ∧ T.ef x ∈ T.TL j ∧ (T.ef x ∈ T.Ω j ∨ T.ef x + step T j μ ∈ T.Ω j) ∧
      T.ef x ∉ T.Ω (j + 1) ∧ T.ef x + step T j μ ∉ T.Ω (j + 1))
  rw [e1, e2, hk]
  exact and_congr Iff.rfl (and_congr hTL (and_congr (or_congr (hcorr x hx j) (hcorr _ hxe j))
    (and_congr (not_congr (hcorr x hx (j + 1))) (not_congr (hcorr _ hxe (j + 1))))))

/-- **A point near a point whose box lies in a set lies in the set**: `y` within `a` of `x`, `z` within `b` of `x`, and
the box of the radius `R ≥ a + b` around `z` in `Y`. -/
lemma mem_of_near {N0 : ℕ} [NeZero N0] {Y : Set (Site N0)} {x y z : Site N0} {a b R : ℤ}
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ R) → ofs z w ∈ Y) (hy : ∀ ν, |(y ν - x ν).valMinAbs| ≤ a)
    (hz : ∀ ν, |(z ν - x ν).valMinAbs| ≤ b) (hN : 2 * (a + b) < (N0 : ℤ)) (hR : a + b ≤ R) : y ∈ Y := by
  rw [ofs_vma z y]
  refine hbox _ fun ν => ?_
  have e : y ν - z ν = (y ν - x ν) + -(z ν - x ν) := by ring
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hy ν)
  have hneg : (-(z ν - x ν)).valMinAbs = -(z ν - x ν).valMinAbs :=
    vma_neg_of_small _ (by have := hz ν; omega)
  have hb' : |(-(z ν - x ν)).valMinAbs| ≤ b := by rw [hneg, abs_neg]; exact hz ν
  show |(y ν - z ν).valMinAbs| ≤ R
  rw [e, vma_add_of_small _ _ (hy ν) hb' hN]
  exact (abs_add_le _ _).trans (by linarith [hy ν, hb'])

/-- **A bond of the layers of a walk sequence has a scale at most `n`**: the walk sequence has no domain above `n`. -/
lemma lbond_scale_le_walk (S : SeqDom) {n mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (c : LBond (walkSeq S n mw hmw hC)) : c.1.1 ≤ n := by
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  by_contra hgt
  push Not at hgt
  have e : (walkSeq S n mw hmw hC).Ω c.1.1 = ∅ := by
    rw [walkSeq_Ω, oldSeq_Ω_gt S hgt]
    rfl
  rw [e] at hΩ
  rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

end Transfer

namespace WGrid

open RetainedGauge

/-- **The bundled setting of `lem:walk-locality-layers`**: a grid map `τ̂` of a set `X̂` under which the domains
`Ω_i`, `i ≤ n`, and the regions correspond on `X̂`, restricted to a set `X` whose points have their boxes of the
radius `2(R_W + 12)M_wa_n` in `X̂`. The partition of unity corresponds at the points of `X` (step (a) of the proof:
the cubes at a point of `X` lie in `X̂`, `hWDir_map_near`), and so do the bonds of the layers with their first end in
`X` (both ends lie in `X̂`, `GridMap.isLayerBond_map`). -/
def ofLayers (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hk : S'.k = S.k) (hL : S'.L = S.L) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM)
    (hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R)
    {ΩD : Set (Tor (ellT S.L S.mT))} {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hWd : S.IsWide ΩD) (hWd' : S'.IsWide ΩD')
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    (Xh : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
    (τh : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n Xh) (hcorrh : τh.LayersCorr)
    (hOh : ∀ x ∈ Xh, S'.ef (τh.map x) ∈ S'.Ω (n + 1) ↔ S.ef x ∈ S.Ω (n + 1))
    (hDh : ∀ x ∈ Xh, S'.ef (τh.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD)
    (X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) (hXs : X ⊆ Xh) (RW : ℕ)
    (hbox : ∀ x ∈ X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((RW : ℤ) + 12) * ((S.L ^ (mw + n) : ℕ) : ℤ)) →
      ofs x w ∈ Xh)
    (e m' : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM)
    (heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM) (hRW : 30 ≤ RW)
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hsz' : (20 + 2 * RW) * S'.L * S'.L ^ mw ≤ S'.L ^ S'.mM) (hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT)
    (hL5 : 5 ≤ S.L) (hmw4 : 4 ≤ mw) : WGrid :=
  have hN0 : SequenceAverages.N0 (walkSeq S n mw hmw hC) = 2 * S.L ^ (S.mT + S.k) :=
    SequenceAverages.N0_eq (walkSeq S n mw hmw hC)
  have hN0' : SequenceAverages.N0 (walkSeq S' n mw hmw' hC') = 2 * S.L ^ (S'.mT + S.k) := by
    rw [SequenceAverages.N0_eq (walkSeq S' n mw hmw' hC'), show (walkSeq S' n mw hmw' hC').L = S.L from hL,
      show (walkSeq S' n mw hmw' hC').k = S.k from hk]
    rfl
  have h8 : 7 * S.L ^ (mw + n) + S.L ^ (mw + n) + 1 ≤ S.L ^ (S.mT + S.k) := by
    have := box_half_size (m := 7) S.Lpos le_rfl hn.le (by omega) hsz hT
    linarith
  have h8' : 7 * S.L ^ (mw + n) + S.L ^ (mw + n) + 1 ≤ S.L ^ (S'.mT + S.k) := by
    have h := box_half_size (m := 7) (j := n) (k := S'.k) S'.Lpos le_rfl (by rw [hk]; exact hn.le) (by omega) hsz' hT'
    rw [hL, hk] at h
    linarith
  have hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC) := by rw [hN0]; omega
  have hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by rw [hN0']; omega
  have hsmZ : 8 * ((S.L ^ (mw + n) : ℕ) : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by
    exact_mod_cast hsm
  have hsmZ' : 8 * ((S.L ^ (mw + n) : ℕ) : ℤ) < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ) := by
    exact_mod_cast hsm'
  have hP0 : (0 : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hRP : 4 * ((S.L ^ (mw + n) : ℕ) : ℤ) ≤ 2 * ((RW : ℤ) + 12) * ((S.L ^ (mw + n) : ℕ) : ℤ) := by
    have : (4 : ℤ) ≤ 2 * ((RW : ℤ) + 12) := by have : (0 : ℤ) ≤ RW := Int.natCast_nonneg _; linarith
    exact mul_le_mul_of_nonneg_right this hP0
  have hkn : n ≤ S.k := hn.le
  haveI : Fact (S.IsWide ΩD) := ⟨hWd⟩
  haveI : Fact (S'.IsWide ΩD') := ⟨hWd'⟩
  have hP1 : (1 : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  -- the forward neighbour of a point of `X` lies in `X̂`
  have hnb : ∀ x ∈ X, ∀ μ : Fin 4, x + unit _ μ ∈ Xh := fun x hx μ => by
    rw [add_unit_eq_ofs]
    exact hbox x hx _ fun i => (abs_single_le_one μ i (c := 1) (by simp)).trans (by linarith)
  -- the scales of the bonds of the layers: `L^j ≤ L^n ≤ M_wa_n`, and `L^j` divides the sides
  have hsc : ∀ j, j ≤ n → ((S.L ^ j : ℕ) : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) ∧
      S.L ^ j ∣ S.L ^ ((walkSeq S n mw hmw hC).mM + n + 1) ∧
      S.L ^ j ∣ SequenceAverages.N0 (walkSeq S n mw hmw hC) ∧ S.L ^ j ∣ SequenceAverages.N0 (walkSeq S' n mw hmw' hC') :=
    fun j hj => by
      refine ⟨by exact_mod_cast Nat.pow_le_pow_right S.Lpos (by omega), pow_dvd_pow _ (by omega), ?_, ?_⟩
      · rw [hN0]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
      · rw [hN0']; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have hsing : ∀ j, j ≤ n → ∀ (μ : Fin 4) i,
      |(Pi.single μ ((S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := fun j hj μ i => by
    by_cases hi : i = μ
    · subst hi
      rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
      exact (hsc j hj).1
    · rw [Pi.single_eq_of_ne hi, abs_zero]
      exact hP0
  ofCorr S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' X
    (τh.restrict hXs) (fun x hx i => hcorrh x (hXs hx) i) (fun x hx => hOh x (hXs hx)) (fun x hx => hDh x (hXs hx))
    (fun x hx μ => by
      have e : τh.map (x + unit _ μ) = τh.map x + unit _ (τh.σ μ) := by
        rw [add_unit_eq_ofs, add_unit_eq_ofs, ← single_comp_symm τh.σ μ 1]
        refine τh.map_ofs (hXs hx) (by rw [← add_unit_eq_ofs]; exact hnb x hx μ) (fun i => ?_) fun i => ?_
        · have := abs_single_le_one μ i (c := 1) (by simp); linarith
        · have := abs_single_le_one μ i (c := 1) (by simp); linarith
      have h := hDh _ (hnb x hx μ)
      rw [e] at h
      exact h) e m' hme heM heM' RW hRW hsz hT hsz' hT' hL5
    hmw4
    (fun q _ hqn _ z hzX hz => by
      have hP : ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_le_pow_right S.Lpos (by omega)
      have hzc : ∀ ν, |(z ν - ciSite q ν).valMinAbs| ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := fun ν =>
        (abs_vma_enl_zero q hz ν).trans hP
      have hz' : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((RW : ℤ) + 12) * ((S.L ^ (mw + n) : ℕ) : ℤ)) → ofs z w ∈ Xh :=
        hbox z hzX
      refine hWDir_map_near S S' hn (by rw [hk]; exact hn) hk hL mw hmw hmw' hC hC' hR4 hR4' hD
        hD' τh hcorrh hDh hsm hsm' q hqn ?_ ?_ (fun w hw => ?_) (hXs hzX) hz
      · exact mem_of_near hz' (fun ν => (abs_vma_enl_zero q (refSite_mem_enl q 0) ν).trans hP) hzc
          (by linarith) (by linarith)
      · exact mem_of_near hz' (fun ν => (abs_vma_enl_zero q (ciSite_mem_enl q 0) ν).trans hP) hzc
          (by linarith) (by linarith)
      · have hws : ∀ i, 2 * |w i| < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := fun i => by
          have := hw i
          linarith
        exact mem_of_near (a := 3 * ((S.L ^ (mw + n) : ℕ) : ℤ)) hz'
          (fun ν => by rw [vma_ofs_sub _ w hws ν]; exact hw ν) hzc (by linarith) (by linarith))
    (fun c hc => by
      have hj := lbond_scale_le_walk S hmw hC c
      obtain ⟨-, hjM, hjN, hjN'⟩ := hsc _ hj
      have hs : ∀ i, 2 * |(Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
          (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := fun i => by
        have := hsing _ hj c.1.2.2 i
        linarith
      have hs' : ∀ i, 2 * |(Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
          (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ) := fun i => by
        have := hsing _ hj c.1.2.2 i
        linarith
      have hend : ofs (initialFine (walkSeq S n mw hmw hC) c) (Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ)) ∈ Xh :=
        hbox _ hc _ fun i => (hsing _ hj c.1.2.2 i).trans (by linarith)
      refine (τh.isLayerBond_map (j := c.1.1) hk hL hcorrh c.1.2.2 (hXs hc) hend hs hs' hjM hjN hjN').2 ?_
      rw [ef_initialFine]
      exact c.property)
    (fun c' w hw he => by
      have hj := lbond_scale_le_walk S' hmw' hC' c'
      obtain ⟨-, hjM, hjN, hjN'⟩ := hsc _ hj
      have hs : ∀ i, 2 * |(Pi.single (τh.σ.symm c'.1.2.2) ((S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
          (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := fun i => by
        have := hsing _ hj (τh.σ.symm c'.1.2.2) i
        linarith
      have hs' : ∀ i, 2 * |(Pi.single (τh.σ.symm c'.1.2.2) ((S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
          (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ) := fun i => by
        have := hsing _ hj (τh.σ.symm c'.1.2.2) i
        linarith
      have hend : ofs w (Pi.single (τh.σ.symm c'.1.2.2) ((S.L ^ c'.1.1 : ℕ) : ℤ)) ∈ Xh :=
        hbox _ hw _ fun i => (hsing _ hj (τh.σ.symm c'.1.2.2) i).trans (by linarith)
      refine (τh.isLayerBond_map (j := c'.1.1) hk hL hcorrh (τh.σ.symm c'.1.2.2) (hXs hw) hend hs hs' hjM hjN hjN').1 ?_
      have e : (walkSeq S' n mw hmw' hC').ef (τh.map w) = c'.1.2.1 :=
        (congrArg (walkSeq S' n mw hmw' hC').ef he).symm.trans (ef_initialFine _ c')
      rw [e, Equiv.apply_symm_apply]
      exact c'.property)

variable (G : WGrid) {Xh : Set (Site (SequenceAverages.N0 G.T))} (τh : GridMap G.T G.T' G.n Xh)
  (hmap : ∀ x, G.τ.map x = τh.map x)

include hmap in
/-- `upN_τn` for a grid map `τ̂` which extends the grid map of the setting, at the sites of its domain. -/
lemma upN_τn_ext {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ Xh) :
    upN (hS G.T') G.T'.mT G.T'.k G.n (G.τn z) = τh.map (upN (hS G.T) G.T.mT G.T.k G.n z) := by
  obtain ⟨h1, h2, h3⟩ := G.dvd_sides
  have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
  show upN (hS G.T') G.T'.mT G.T'.k G.n
      (crd G.T' G.n (G.T'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z)))) = _
  rw [hmap]
  exact upN_crd G.T' G.n G.n_le_kT' _ (τh.inLat_map rfl h1 h2 h3 hL hz (G.inLat_upN z))

include hmap in
/-- `τn_ofs` for an extension `τ̂`, at the sites of its domain. -/
lemma τn_ofs_ext {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (v : Fin 4 → ℤ)
    (hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ Xh) (hzv : upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ Xh)
    (hs : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ))
    (hs' : ∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τn (ofs z v) = ofs (G.τn z) (v ∘ τh.σ.symm) := by
  have hhh : hS G.T' = hS G.T := G.hS_eq
  apply RetainedUnit.ups_injective' (hS G.T') G.T'.mT G.T'.k G.n G.n_le_kT'
  rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo,
    G.upN_τn_ext τh hmap hzv, upN_ofs _ _ _ _ G.n_le_kT', G.upN_τn_ext τh hmap hz]
  have hzv' := hzv
  rw [upN_ofs _ _ _ _ G.n_le_kT] at hzv' ⊢
  rw [τh.map_ofs hz hzv' hs hs']
  congr 1
  funext i
  simp only [Function.comp_apply, hhh]

include hmap in
/-- `stepO_corr` for an extension `τ̂` which maps `𝒪 ∩ X̂` onto `𝒪' ∩ τ̂(X̂)`. -/
lemma stepO_corr_ext (hOh : ∀ x ∈ Xh, G.S'.ef (τh.map x) ∈ G.S'.Ω (G.n + 1) ↔ G.S.ef x ∈ G.S.Ω (G.n + 1))
    {u : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hu : upN (hS G.T) G.T.mT G.T.k G.n u ∈ Xh) :
    levelPoint G.S' G.n (G.τn u) ∈ stepO G.S' G.n ↔ levelPoint G.S G.n u ∈ stepO G.S G.n := by
  have e : (levelPoint G.S' G.n (G.τn u) ∈ stepO G.S' G.n) =
      (G.S'.ef (τh.map (upN (hS G.T) G.T.mT G.T.k G.n u)) ∈ stepO G.S' G.n) :=
    congrArg (fun p => p ∈ stepO G.S' G.n) ((levelPoint_eq_ef G.S' G.n_le_kT' _).trans
      (congrArg G.S'.ef (G.upN_τn_ext τh hmap hu)))
  have e' : (levelPoint G.S G.n u ∈ stepO G.S G.n) =
      (G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n u) ∈ stepO G.S G.n) :=
    congrArg (fun p => p ∈ stepO G.S G.n) (levelPoint_eq_ef G.S G.n_le_kT u)
  rw [e, e']
  exact hOh _ hu

include hmap in
/-- **The bonds of `𝖻(𝒪)` correspond** at a bond of the layers with its first end in `X`, when `τ` extends to a grid
map `τ̂` of a set `X̂` which contains the box of the radius `aₙ` around every point of `X` and maps `𝒪 ∩ X̂` onto
`𝒪' ∩ τ̂(X̂)`: both ends of the bond lie in `X̂`. -/
theorem hbO_of_ext (hXs : G.X ⊆ Xh)
    (hOh : ∀ x ∈ Xh, G.S'.ef (τh.map x) ∈ G.S'.Ω (G.n + 1) ↔ G.S.ef x ∈ G.S.Ω (G.n + 1))
    (hbox : ∀ x ∈ G.X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((G.S.L ^ G.n : ℕ) : ℤ)) → ofs x w ∈ Xh)
    (hσ : G.τ.σ = τh.σ) :
    ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c := fun c hc => by
  by_cases hsc : c.1.1 = G.n
  · obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
    rw [fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz',
      fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz]
    have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
    have hh1 := G.hS_pos
    have he1 : ∀ i, |(Pi.single c.1.2.2 (1 : ℤ) : Fin 4 → ℤ) i| ≤ ((hS G.T : ℕ) : ℤ) := fun i =>
      (abs_single_le_one c.1.2.2 i (c := 1) (by simp)).trans (by exact_mod_cast hh1)
    obtain ⟨hs, hs'⟩ := G.small_off _ he1
    have hLh : G.T.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
    have hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ Xh := by
      rw [upN_ofs _ _ _ _ G.n_le_kT]
      refine hbox _ hzX _ fun i => ?_
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 := abs_single_le_one c.1.2.2 i (c := (1 : ℤ)) (by simp)
      have e : ((2 * hS G.T + 1) ^ G.n : ℕ) = G.S.L ^ G.n := by rw [← hLh]; rfl
      rw [e]
      have h0 : (0 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hτe := G.τn_ofs_ext τh hmap _ (hXs hzX) hwe hs hs'
    have e' : ((G.τn z : Site (nn (hS G.S') G.S'.mT G.S'.k G.n)) + unit _ (G.τ.σ c.1.2.2)) =
        G.τn (ofs z (Pi.single c.1.2.2 1)) := (add_unit_eq_ofs _ (G.τ.σ c.1.2.2)).trans
      ((congrArg (ofs _) (by rw [hσ]; exact (single_comp_symm τh.σ c.1.2.2 1).symm)).trans hτe.symm)
    have e : ((z : Site (nn (hS G.S) G.S.mT G.S.k G.n)) + unit _ c.1.2.2) = ofs z (Pi.single c.1.2.2 1) :=
      add_unit_eq_ofs _ c.1.2.2
    have h2 := G.stepO_corr_ext τh hmap hOh hwe
    exact or_congr (G.stepO_corr hzX)
      ((congrArg (fun p => levelPoint G.S' G.n p ∈ stepO G.S' G.n) e').to_iff.trans
        (h2.trans (congrArg (fun p => levelPoint G.S G.n p ∈ stepO G.S G.n) e).to_iff.symm))
  · have hn : ∀ {S : SeqDom} (c : LBond (oldSeq S G.n)), RetainedUnit.FromBO S G.n c → c.1.1 = G.n := by
      rintro S c ⟨b, -, hb⟩
      exact (congrArg Prod.fst hb).symm
    exact iff_of_false (fun h => hsc (hn _ h)) (fun h => hsc (hn _ h))

/-- **The setting `ofLayers` is built and carries the bonds of `𝖻(𝒪)`** (`lem:walk-locality-layers`): its domain is `X`,
its grid map is `τ̂` on `X`, its radii are those of `ofCorr`, and a bond of the layers with its first end in `X` comes
from `𝖻(𝒪)` if and only if its image comes from `𝖻(𝒪')`, both of its ends lying in `X̂` (`hbO_of_ext`). With these, the
theorems of `WalkLocalityFams` (`walkLocality_leaf`, `walkLocality_biP`, `walkLocality_ufwK_bO`, `walkLocality_uipK`,
`walkLocality_mwT`, `walkLocality_sqrt`, `walkLocality_log`, …), proved for every bundled setting, give the conclusion
of `lem:walk-locality` at `ofLayers` for the walks with `X⁺(ω) ⊂ X`. -/
theorem ofLayers_spec (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hk : S'.k = S.k) (hL : S'.L = S.L) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM)
    (hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R)
    {ΩD : Set (Tor (ellT S.L S.mT))} {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hWd : S.IsWide ΩD) (hWd' : S'.IsWide ΩD')
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    (Xh : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
    (τh : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n Xh) (hcorrh : τh.LayersCorr)
    (hOh : ∀ x ∈ Xh, S'.ef (τh.map x) ∈ S'.Ω (n + 1) ↔ S.ef x ∈ S.Ω (n + 1))
    (hDh : ∀ x ∈ Xh, S'.ef (τh.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD)
    (X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) (hXs : X ⊆ Xh) (RW : ℕ)
    (hbox : ∀ x ∈ X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((RW : ℤ) + 12) * ((S.L ^ (mw + n) : ℕ) : ℤ)) →
      ofs x w ∈ Xh)
    (e m' : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM)
    (heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM) (hRW : 30 ≤ RW)
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hsz' : (20 + 2 * RW) * S'.L * S'.L ^ mw ≤ S'.L ^ S'.mM) (hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT)
    (hL5 : 5 ≤ S.L) (hmw4 : 4 ≤ mw)  :
    (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).X = X ∧
    (∀ x, (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).τ.map x = τh.map x) ∧
    (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).Built ∧
    ∀ (c : LBond (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).T)
      (hc : initialFine _ c ∈ (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).X),
      RetainedUnit.FromBO S' n ((ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).lbMap c hc) ↔
        RetainedUnit.FromBO S n c := by
  refine ⟨rfl, fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  have hP0 : (0 : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hn' : ((S.L ^ n : ℕ) : ℤ) ≤ 2 * ((RW : ℤ) + 12) * ((S.L ^ (mw + n) : ℕ) : ℤ) := by
    have h1 : ((S.L ^ n : ℕ) : ℤ) ≤ ((S.L ^ (mw + n) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right S.Lpos (by omega)
    have h2 : (1 : ℤ) ≤ 2 * ((RW : ℤ) + 12) := by have : (0 : ℤ) ≤ RW := Int.natCast_nonneg _; linarith
    nlinarith
  exact (ofLayers S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' Xh τh hcorrh hOh hDh X hXs RW hbox e m' hme heM heM' hRW hsz hT
      hsz' hT' hL5 hmw4).hbO_of_ext τh (fun _ => rfl) hXs hOh
    (fun x hx w hw => hbox x hx w fun i => (hw i).trans hn') rfl

end WGrid

end GridMaps
end CoreLean
