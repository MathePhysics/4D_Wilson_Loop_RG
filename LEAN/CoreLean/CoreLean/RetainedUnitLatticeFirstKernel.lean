module

public import CoreLean.RetainedUnitLatticeCmap

@[expose] public section

/-! # `thm:unit-lattice`(ii): the first term of the kernel of the form

The first term of `⟨B, Δ^{(n)}B'⟩` is `(μ, ((QG₁Q^*)⁻¹ − 𝖺)ν)_w` for `μ = embB B`, `ν = embB B'`. The operator
`(QG₁Q^*)⁻¹` is the layer Green solve (`retainedLayerInverseL`), whose columns obey the kernel bound
`eq:layer-kernel` of the Landau theorem (`RetainedLandauLayerKernelBounds`): on single bonds
`‖(QG₁Q^*)⁻¹δ_pv(c)‖ ≤ Ba_c⁻²e^{−δd(y_c, y_p)}‖v‖`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing BlockFormDirichlet

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Layer

variable {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **A column of the layer Green solve**: for `v ∈ 𝔤^c`,
`‖(QG₁Q^*)⁻¹δ_pv(c)‖ ≤ Ba_c⁻²e^{−δd(y_c, y_p)}‖v‖`, zero off the retained layer bonds. -/
lemma invL_single_le {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} {δ B : ℝ} (hB : 0 ≤ B)
    (hK : WalkLocal.RetainedLandauLayerKernelBounds hG ΩD U F δ B) (p c : LBond S) {v : Mat} (hv : v ∈ G.lieC) :
    ‖WalkLocal.retainedLayerInverseL hG ΩD U F (Pi.single p v) c‖ ≤
      B * c.ac⁻¹ ^ 2 *
        Real.exp (-(δ * WalkLocal.dB S (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p))) * ‖v‖ := by
  have hR : 0 ≤ B * c.ac⁻¹ ^ 2 *
      Real.exp (-(δ * WalkLocal.dB S (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p))) * ‖v‖ := by
    have := c.ac_pos; positivity
  rw [WalkLocal.retainedLayerInverseL_apply]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [extendLayerData, dif_pos hc]
    by_cases hp : p ∈ retainedLayerBonds S ΩD
    · have hap : 0 < p.ac := p.ac_pos
      set Z : Mat := ((↑(p.ac ^ 4) : ℂ)) • v with hZ
      have hZm : Z ∈ G.lieC := by
        rw [hZ, ← GaugeGroup.mem_lieCSubmodule hG]
        exact Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2 hv)
      have e : (fun q : retainedLayerBonds S ΩD => (Pi.single p v : LBond S → Mat) q.val) =
          Pi.single (⟨p, hp⟩ : retainedLayerBonds S ΩD)
            ((↑((⟨p, hp⟩ : retainedLayerBonds S ΩD).val.ac ^ 4) : ℂ)⁻¹ • Z) := by
        funext q
        have e2 : ((↑(p.ac ^ 4) : ℂ))⁻¹ • Z = v := by
          rw [hZ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (pow_pos hap 4).ne'), one_smul]
        by_cases hq : q = ⟨p, hp⟩
        · subst hq; simp only [Pi.single_eq_same]; exact e2.symm
        · have hq' : q.val ≠ p := fun h' => hq (Subtype.ext h')
          rw [Pi.single_eq_of_ne hq', Pi.single_eq_of_ne hq]
      rw [e]
      have h := hK ⟨c, hc⟩ ⟨p, hp⟩ Z hZm
      have hn : ‖Z‖ = p.ac ^ 4 * ‖v‖ := by
        rw [hZ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hap.le _)]
      refine h.trans (le_of_eq ?_)
      simp only
      rw [hn]
      field_simp
    · have e : (fun q : retainedLayerBonds S ΩD => (Pi.single p v : LBond S → Mat) q.val) = 0 := by
        funext q
        have hq : q.val ≠ p := fun h' => hp (h' ▸ q.2)
        simp [Pi.single_apply, hq]
      rw [e, map_zero]
      simpa using hR
  · simp only [extendLayerData, dif_neg hc, norm_zero]
    exact hR

/-- The operator `(QG₁Q^*)⁻¹ − 𝖺` of the first term. -/
def firstL (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) : Module.End ℂ (LBond S → Mat) :=
  WalkLocal.retainedLayerInverseL hG ΩD U F - mulW (fun c : LBond S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)

lemma firstL_apply (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (ν : LBond S → Mat) (c : LBond S) :
    firstL hG ΩD U F ν c = WalkLocal.retainedLayerInverseL hG ΩD U F ν c - (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • ν c := rfl

/-- **The first term on two functions of the layer bonds**: for `ν` with values in `𝔤^c`,
`|(μ, ((QG₁Q^*)⁻¹ − 𝖺)ν)_w| ≤ Σ_{c,p}Ba_c²e^{−δd(y_c, y_p)}‖μ(c)‖‖ν(p)‖ + Σ_ca_c²‖μ(c)‖‖ν(c)‖`. -/
theorem first_pair_le {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} {δ B : ℝ} (hB : 0 ≤ B)
    (hK : WalkLocal.RetainedLandauLayerKernelBounds hG ΩD U F δ B) (μ ν : LBond S → Mat)
    (hν : ∀ p, ν p ∈ G.lieC) :
    ‖pairLB S N μ (firstL hG ΩD U F ν)‖ ≤
      ∑ c : LBond S, ∑ p : LBond S, B * c.ac ^ 2 *
          Real.exp (-(δ * WalkLocal.dB S (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p))) *
            ‖μ c‖ * ‖ν p‖ +
        ∑ c : LBond S, c.ac ^ 2 * ‖μ c‖ * ‖ν c‖ := by
  classical
  set dec : LBond S → LBond S → ℝ := fun c p =>
    Real.exp (-(δ * WalkLocal.dB S (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p))) with hdec
  -- the columns
  have hinv : ∀ c, ‖WalkLocal.retainedLayerInverseL hG ΩD U F ν c‖ ≤
      ∑ p : LBond S, B * c.ac⁻¹ ^ 2 * dec c p * ‖ν p‖ := fun c => by
    have hsum : ν = ∑ p, Pi.single p (ν p) := (Finset.univ_sum_single ν).symm
    conv_lhs => rw [hsum, map_sum, Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => invL_single_le hG hB hK p c (hν p))
  have hX : ∀ c, ‖firstL hG ΩD U F ν c‖ ≤
      ∑ p : LBond S, B * c.ac⁻¹ ^ 2 * dec c p * ‖ν p‖ + c.ac⁻¹ ^ 2 * ‖ν c‖ := fun c => by
    have hac := c.ac_pos
    rw [firstL_apply]
    refine (norm_sub_le _ _).trans (add_le_add (hinv c) (le_of_eq ?_))
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hac.le, inv_pow]
  -- the pairing
  have hP : ‖pairLB S N μ (firstL hG ΩD U F ν)‖ ≤
      ∑ c : LBond S, c.ac ^ 4 * (‖μ c‖ * ‖firstL hG ΩD U F ν c‖) := by
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
    exact mul_le_mul_of_nonneg_left (norm_ntr_le_mul _ _) (pow_nonneg c.ac_pos.le _)
  refine hP.trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have hac := c.ac_pos
  have hmc := norm_nonneg (μ c)
  calc c.ac ^ 4 * (‖μ c‖ * ‖firstL hG ΩD U F ν c‖)
      ≤ c.ac ^ 4 * (‖μ c‖ * (∑ p : LBond S, B * c.ac⁻¹ ^ 2 * dec c p * ‖ν p‖ + c.ac⁻¹ ^ 2 * ‖ν c‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hX c) hmc) (by positivity)
    _ = ∑ p : LBond S, B * c.ac ^ 2 * dec c p * ‖μ c‖ * ‖ν p‖ + c.ac ^ 2 * ‖μ c‖ * ‖ν c‖ := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_
          field_simp
        · field_simp

end Layer

/-! ### The distance of the centres of two layer bonds of the scale `n` -/

section Centres

open MultiscaleAverages RetainedGauge

/-- **The centres of the blocks of two layer bonds of the layer `n`** of the old sequence are at the weighted distance
at least `|b − b'|_∞ − 2` in the units of the layer: the fine points of the bonds are `L^n` apart per step of the
layer, each centre lies within `½(L^{j} − 1) ≤ ½(L^n − 1)` of its point, and `d ≥ |·|_∞/L^n` since `Ω_{n+1} = ∅` for
the old sequence (`dF_ge_dinf`). -/
theorem dB_layer_ge (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (c p : LBond (oldSeq S n))
    (b b' : Fin 4 × Site (nn (hS S) S.mT S.k n)) (hc : c.1.2.1 = levelPoint S n b.2)
    (hp : p.1.2.1 = levelPoint S n b'.2) :
    (Blocks.dinf b.2 b'.2 : ℝ) - 2 ≤
      WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p) := by
  set xc := LayerBump.initialFine (oldSeq S n) c with hxc
  set xp := LayerBump.initialFine (oldSeq S n) p with hxp
  have hL : 0 < S.L := S.Lpos
  have hLodd : Odd S.L := S.L_odd
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := by positivity
  -- `d(y_c, y_p) ≥ |y_c − y_p|_∞/L^n`
  have hdF : (Blocks.dinf (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp) : ℝ) /
      (S.L : ℝ) ^ n ≤ WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p) :=
    SeqDom.dF_ge_dinf (oldSeq S n) (oldSeq_Ω_gt S (Nat.lt_succ_self n)) _ _
  -- the centres are near the points
  have hcen : ∀ x : Site (SequenceAverages.N0 (oldSeq S n)),
      2 * (Blocks.dinf x (SmallFieldBlocks.bc (oldSeq S n).toDomSeq x) : ℝ) + 1 ≤ (S.L : ℝ) ^ n := fun x => by
    have h1 : Blocks.dinf x (SmallFieldBlocks.bc (oldSeq S n).toDomSeq x) ≤ Blocks.half S.L ((oldSeq S n).toDomSeq.sc x) :=
      Finset.sup_le fun ν _ => Blocks.cd_sub_cen1_le hLodd _ (x ν)
    have h2 := Blocks.two_half_add_one hLodd ((oldSeq S n).toDomSeq.sc x)
    have h3 : S.L ^ ((oldSeq S n).toDomSeq.sc x) ≤ S.L ^ n := Nat.pow_le_pow_right hL (sc_oldSeq_le_n S n x)
    have h4 : 2 * Blocks.dinf x (SmallFieldBlocks.bc (oldSeq S n).toDomSeq x) + 1 ≤ S.L ^ n := by omega
    exact_mod_cast h4
  -- the fine points are `L^n` apart per step of the layer
  have hfine : (Blocks.dinf xc xp : ℝ) = (S.L : ℝ) ^ n * Blocks.dinf b.2 b'.2 := by
    have e1 : ‖(oldSeq S n).ef xc - (oldSeq S n).ef xp‖ = Blocks.dinf xc xp * eta S.L S.k :=
      norm_emb_sub hL (SequenceAverages.N0_eq (oldSeq S n)) xc xp
    have e2 : ‖levelPoint S n b.2 - levelPoint S n b'.2‖ = Blocks.dinf b.2 b'.2 * eta S.L (S.k - n) := by
      have hN : nn (hS S) S.mT S.k n = 2 * S.L ^ (S.mT + (S.k - n)) := by
        rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq]
      exact norm_emb_sub hL hN b.2 b'.2
    have e3 : (oldSeq S n).ef xc = levelPoint S n b.2 := by rw [hxc, LayerBump.ef_initialFine, hc]
    have e4 : (oldSeq S n).ef xp = levelPoint S n b'.2 := by rw [hxp, LayerBump.ef_initialFine, hp]
    have e5 : eta S.L (S.k - n) = (S.L : ℝ) ^ n * eta S.L S.k := by
      unfold eta
      have hk : (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ n * (S.L : ℝ) ^ (S.k - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hn]
      rw [hk]
      have : (S.L : ℝ) ^ n ≠ 0 := hLn.ne'
      field_simp
    have hx : ‖(oldSeq S n).ef xc - (oldSeq S n).ef xp‖ = ‖levelPoint S n b.2 - levelPoint S n b'.2‖ := by
      rw [e3, e4]
      exact rfl
    rw [hx, e2, e5] at e1
    have he := eta_pos (k := S.k) hL
    have : (Blocks.dinf xc xp : ℝ) * eta S.L S.k = ((S.L : ℝ) ^ n * Blocks.dinf b.2 b'.2) * eta S.L S.k := by
      rw [← e1]; ring
    exact mul_right_cancel₀ he.ne' this
  -- the triangle inequality
  have ht1 := Blocks.dinf_triangle xc (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) xp
  have ht2 := Blocks.dinf_triangle (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp) xp
  rw [Blocks.dinf_comm (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp) xp] at ht2
  have ht : (Blocks.dinf xc xp : ℝ) ≤ Blocks.dinf xc (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) +
      (Blocks.dinf (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp) +
        Blocks.dinf xp (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp)) := by
    exact_mod_cast ht1.trans (Nat.add_le_add_left ht2 _)
  have hc1 := hcen xc
  have hc2 := hcen xp
  rw [hfine] at ht
  have key : ((S.L : ℝ) ^ n) * ((Blocks.dinf b.2 b'.2 : ℝ) - 2) ≤
      (Blocks.dinf (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xc) (SmallFieldBlocks.bc (oldSeq S n).toDomSeq xp) : ℝ) := by
    nlinarith
  refine le_trans ?_ hdF
  rw [le_div_iff₀ hLn]
  linarith

end Centres

end RetainedUnit
end CoreLean

end
