module

public import CoreLean.WilsonLoop.Core.BondAverageBounds
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.CutSourceSizes

/-!
# The part of the source of the third field with the averages

The last part of the source of the third field in its frame is `(1 - θ)Q^Tθ₁μ`, with the averages
`Q` of the outer part of the cut sequence and the data `μ(c) = I_c^TJ'` (Core `def:chain-fields`,
`lem:cut-source-size`).  It is a form `p`, and this file bounds it by the supremum of `μ`.

## Main definitions

* `Label.AreSmallOld.IsLiftDataBound`: `a_h³‖μ(c)‖ ≤ m` at the contributing bonds of a domain.
* `Label.HasLiftEstimate`: the bound `R³‖μ‖_∞ ≤ C_μr`, `R = a_h`, of the Core, as a property of the
  numbers `C_μ` and `r₀`.

## Main statements

* `Label.exists_isOfUnitSizeOn_pairSource_zero`: the last part is of the size `32Nm`, for a form
  `𝔞` below a constant which depends on `L` and `G` only.

## Implementation notes

* **The estimate of the lifts.**  The Core proves `R³‖μ‖_∞ ≤ Cr` in the proof of
  `lem:cut-source-size`, by the second-order expansion of the averages, from one scale to the next.
  Here it is the hypothesis `Label.HasLiftEstimate`.  Its constants are chosen before the lattice,
  the sequence, and `M_c`.
* **The bound of `Q^T`.**  The Core quotes `prop:parameter-field`(viii).  Here it comes from the
  bounds of the averages, `SequenceOperators.exists_retainedAverageLocalBounds`: near the bond the
  configuration is `e^{ia₀𝔞}`, and off the sites near the surface `𝔞` can be replaced by `0`.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `prop:parameter-field`(viii),
  `eq:average-kernels`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Label

namespace AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The bound `a_h³‖μ(c)‖ ≤ m` of the data `μ(c) = I_c^TJ(𝐔)`** (Core, the proof of
`lem:cut-source-size`: `R³‖μ‖_∞`), at the contributing bonds `c` whose blocks lie in the cubes of
the domain `Y`. -/
def IsLiftDataBound (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (Y : Finset (C.pi n ℓ.ord_le).Idx) (U : Config N C.size) (m : ℝ) : Prop :=
  ∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟],
    C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆ (C.pi n ℓ.ord_le).unionSites Y →
      C.spacing (P.oldOrder n) ^ 3 * ‖h𝒳.pairLiftData 𝔟 hL U c‖ ≤ m

end AreSmallOld

/-- **The estimate `R³‖μ‖_∞ ≤ C_μ r` of the lifts** (Core, the proof of `lem:cut-source-size`), for
the block size `L` and the numbers `C_μ` and `r₀`: at every configuration `e^{ia₀𝔞}V` near the
surface, in the sense of the supposition (b) of the lemma (`IsSurfaceMove`), with a bound `r ≤ r₀`.
The numbers come before the lattice, the label, the sequences and `M_c`. -/
def HasLiftEstimate (G : GaugeGroup N) (L : ℕ) (Cμ r₀ : ℝ) : Prop :=
  ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} (_ : C.L = L)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (_ : 1 ≤ 𝔟.eMc)
    (_ : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {β r : ℝ} {V : Config N C.size}
    {A : Form1 N C.size} (_ : 0 ≤ r) (_ : r ≤ r₀)
    (_ : IsSurfaceMove G (ℓ.chainNbhd P 𝒳 2) (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r V A),
    h𝒳.IsLiftDataBound 𝔟 hL Y (expMul (C.spacing 0 : ℂ) A V) (Cμ * r)

section

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

omit [NeZero N] in
/-- The bound (b) of the values of `𝔞` at the sites near the surface. -/
theorem _root_.CoreLean.WilsonLoop.IsSurfaceMove.mul_norm_le {S : Scales}
    {W T : Finset (Site S.size)} {h : ℕ} {β r : ℝ} {V : Config N S.size} {A : Form1 N S.size}
    (H : IsSurfaceMove G W T h β r V A) (hr : 0 ≤ r) {x : Site S.size} (hx : x ∈ T) (μ : Fin 4) :
    S.spacing h * ‖A μ x‖ ≤ r := by
  by_cases hxW : x ∈ siteNbhd W 3
  · simpa [H.form_eq_zero x hxW μ] using hr
  · exact (mul_norm_le_unitNorm (S.spacing_pos h).le μ).trans
      (H.unitNorm_le x (mem_sdiff.2 ⟨hx, fun h ↦ hxW (siteNbhd_mono subset_rfl (by norm_num) h)⟩))

omit [NeZero N] in
/-- The blocks of a contributing bond at a site of the domain are sites of the domain near the
surface, and lie off `𝒲₂`. -/
theorem AreSmallOld.bondCells_subset_surfaceSites (he : 1 ≤ 𝔟.eMc)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) {x : Site C.size}
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hx : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
    C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆
      ℓ.surfaceSites P 𝒳 Y 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2 := fun z hz ↦ by
  have key {y} (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :=
    h𝒳.mem_and_notMem_siteNbhd_of_mem_liftBonds hL 𝔟.M₁_le 𝔟.eMc_add_two_le he hc hy
  refine mem_sdiff.2 ⟨mem_inter.2 ⟨h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY
    (mem_inter.2 ⟨hxY, (key hx).1⟩) (mem_siteNbhd.2 ⟨x, mem_singleton_self x, ?_⟩), (key hz).1⟩,
    fun h ↦ (key hz).2 (subset_siteNbhd _ _ h)⟩
  exact (Nat.le_succ _).trans (AreSmallOld.dinf_add_one_le_of_mem_liftBonds he hc hx hz)

end

/-- **The part of the source with the averages** (Core, the proof of `lem:cut-source-size`: "the
third term is a form `p` with `R³‖p‖_∞ ≤ Cr`"), for a constant `a > 0` which depends on `L` and `G`
only: if the configuration is `e^{ia₀𝔞}V` near the surface with a bound `r ≤ a`, and
`a_h³‖μ‖_∞ ≤ m`, then `(1 - θ)Q^Tθ₁μ` is at most `32Nm` in the units of the old sequence, at the
sites of the domain. -/
theorem exists_isOfUnitSizeOn_pairSource_zero (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ}
    (hL₃ : 3 ≤ L) : ∃ a > 0, ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} (_ : C.L = L)
      (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {θ θ₁ : Site C.size → ℝ}
      (_ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (_ : ∀ x, θ x ∈ Set.Icc 0 1)
      (_ : ∀ x, θ₁ x ∈ Set.Icc 0 1) {β r m : ℝ} {V : Config N C.size} {A : Form1 N C.size}
      (_ : 0 ≤ r) (_ : r ≤ a) (_ : 0 ≤ m)
      (_ : IsSurfaceMove G (ℓ.chainNbhd P 𝒳 2) (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r V A)
      (_ : h𝒳.IsLiftDataBound 𝔟 hL Y (expMul (C.spacing 0 : ℂ) A V) m) {U : Config N C.size}
      {X : Finset (Site C.size)} (_ : X ⊆ (C.pi n ℓ.ord_le).unionSites Y),
      (SecondEntryForms.ofP (h𝒳.pairSource 𝔟 hL θ θ₁ (expMul (C.spacing 0 : ℂ) A V)
        0)).IsOfUnitSizeOn (h𝒳.chainOldSeq hL) U X β (32 * N * m) := by
  classical
  obtain ⟨a, ha, hQ⟩ := exists_retainedAverageLocalBounds G hL₃
  refine ⟨a, ha, fun {C n ℓ P 𝒳 Y} hCL h𝒳 𝔟 hL he hY {θ θ₁} hθ hθ₀ hθ₁ {β r m V A} hr hra hm H hμ
    {U X} hX ↦ ?_⟩
  set W := ℓ.chainNbhd P 𝒳 2
  set T := ℓ.surfaceSites P 𝒳 Y 𝔟.eMc
  set E₀ := expMul (C.spacing 0 : ℂ) A V
  have hah := C.spacing_pos (P.oldOrder n)
  have key (x : Site C.size) (hx : x ∈ X)
      (hxW : x ∈ siteNbhd W (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) (μ : Fin 4) :
      C.spacing (P.oldOrder n) ^ 3 * ‖h𝒳.pairSource 𝔟 hL θ θ₁ E₀ 0 μ x‖ ≤ 32 * N * m := by
    set D := outerSeq[h𝒳, hL, 𝔟]
    have hE := D.size_eq_N0
    -- the form `𝔞` cut off at the sites near the surface
    set A' : Form1 N C.size := fun i z ↦ if z ∈ T then A i z else 0 with hA'
    set Z : Form1 N (SequenceAverages.N0 D.toSeqDom) := Form1.cast hE ((C.spacing 0 : ℂ) • A')
    have hset (c : LBond D.toSeqDom) : IsBondLiftSetting G a 1 Z c := by
      refine .of_one ha.le fun i z hz _ ↦ ?_
      rw [show Z i z = (C.spacing 0 : ℂ) • A' i (z.cast hE.symm) from Form1.cast_apply_eq ..]
      by_cases hzT : z.cast hE.symm ∈ T
      · have hc : c.1.1 ≤ P.oldOrder n := not_lt.1 fun h ↦
          h𝒳.notMem_siteNbhd_of_mem_bondCells_of_oldOrder_lt hL 𝔟.M₁_le 𝔟.eMc_add_two_le
            (DomainSeq.mem_layerBonds_lbondSite _ c) h
            (DomainSeq.mem_bondCells_of_mem_blocks hz) (mem_inter.1 hzT).2
        have h₁ : (C.L : ℝ) ^ c.1.1 * C.spacing 0 ≤ C.spacing (P.oldOrder n) :=
          (C.spacing_eq_pow_mul c.1.1).symm.trans_le (C.spacing_monotone hc)
        rw [hA', norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le,
          ← mul_assoc]
        dsimp only
        rw [ite_eq_left hzT]
        exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans
          ((H.mul_norm_le hr hzT i).trans hra)
      · simpa [hA', hzT] using ha.le
    have hloc := hQ D.toSeqDom hCL (show 2 ≤ C.mT by
      have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) 1 Z hset
    have hcells {c : LBond D.toSeqDom} (hxc : (D.toSeqDom.ef (x.cast hE), μ) ∈
        D.toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2) :
        x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := by
      simpa using (AreSmallOld.mem_bondCells_of_mem_Bc hxc).1
    have hsub {c : LBond D.toSeqDom} (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc D)
        (hxc : (D.toSeqDom.ef (x.cast hE), μ) ∈ D.toSeqDom.Bc c.1.1 c.1.2.1 c.1.2.2) :=
      AreSmallOld.bondCells_subset_surfaceSites he hY hc (hX hx) (hcells hxc)
    have hcongr := QseqStar_apply_congr_config (S := D.toSeqDom) (U := E₀.cast hE)
      (U' := moveC 1 Z) (i := μ) (x := x.cast hE)
      (μ := fun c ↦ (θ₁ (D.lbondCentre c) : ℂ) • h𝒳.pairLiftData 𝔟 hL E₀ c) fun c hc hxc i z hz ↦ by
        have hc' : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc D := by
          by_contra h
          exact hc (by rw [AreSmallOld.pairLiftData, Set.indicator_of_notMem h, smul_zero])
        obtain ⟨hzT, hzW⟩ := mem_sdiff.1 (hsub hc' hxc (AreSmallOld.mem_bondCells_of_mem_Bc hz).1)
        have hV := H.eq_one (i, z.cast hE.symm) (fun h ↦ hzW (mem_bondsIn.1 h).1) hzT
        rw [Config.cast_apply_eq, moveC,
          show Z i z = (C.spacing 0 : ℂ) • A' i (z.cast hE.symm) from Form1.cast_apply_eq ..]
        simp only [E₀, expMul, hV, hA', smul_smul]
        rw [ite_eq_left hzT]
        rfl
    have hR : 2 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM :=
      show 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc from
        Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by omega) C.L)
    have hb := norm_QseqStar_apply_le hloc hR (m := m / C.spacing (P.oldOrder n) ^ 3)
      (μ := fun c ↦ (θ₁ (D.lbondCentre c) : ℂ) • h𝒳.pairLiftData 𝔟 hL E₀ c) (by positivity)
      (i := μ) (x := x.cast hE) fun c hxc ↦ by
        by_cases hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc D
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hθ₁ _).1]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hθ₁ _).2).trans ?_
          rw [le_div_iff₀' (by positivity)]
          exact hμ c hc ((hsub hc hxc).trans (sdiff_subset.trans inter_subset_left))
        · rw [AreSmallOld.pairLiftData, Set.indicator_of_notMem hc, smul_zero, norm_zero]
          positivity
    rw [← hcongr] at hb
    have hθx : ‖(1 - θ x : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (hθ₀ x).2)]
      linarith [(hθ₀ x).1]
    have hj : ‖h𝒳.pairSource 𝔟 hL θ θ₁ E₀ 0 μ x‖ ≤
        16 * N * 2 * (m / C.spacing (P.oldOrder n) ^ 3) := by
      rw [AreSmallOld.pairSource, Form1.cast_apply_eq, cutSource]
      simp only [Form1.cast_apply_eq, Pi.zero_apply, smul_zero, zero_add, Site.cast_cast,
        Site.cast_rfl]
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθx).trans hb
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_
    field_simp
    ring
  intro x hx
  refine SecondEntryForms.isOfSizeOn_ofP (by positivity) fun b _ hbx ↦ ?_
  obtain ⟨μ, y⟩ := b
  obtain rfl : y = x := mem_singleton.1 hbx
  by_cases hxW : y ∈ siteNbhd W (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  · refine le_trans ?_ (key y hx hxW μ)
    have := C.spacing_monotone (h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le (x := y) (z := y)
      (by simp [Transports.d1_self]) hxW)
    have := C.spacing_pos ((h𝒳.chainOldSeq hL).toDomSeq.sc y)
    dsimp only
    gcongr
  · rw [AreSmallOld.pairSource_apply_eq_zero hθ he hxW, norm_zero, mul_zero]
    positivity

end Label

end CoreLean.WilsonLoop
