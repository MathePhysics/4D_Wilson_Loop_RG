module

public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.OctantGauge
public import CoreLean.WilsonLoop.Core.SecondFamilyTrivial

/-!
# The terms of the second family at one base point

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The second family", and `prop:chain-real`: the sum over the domains `X` of one base point `z` of a scale `j` of the terms
`𝐄_c^{(j)}(X, ·, z) - 𝐄_c^{(j)}(X, id, z)` at a real field.

* `RegularFamily.IsRegularAlong.norm_sum_sub_trivial_le`: the bound without the regularity of the field, at most `2 E^c_j c_dom`.
* `exists_norm_sum_second_le`: at a field which is regular near `z` in the unit `a_p`, `p > j`, the sum has the factor `L^{-4(p-j)}`, which the number of the base points of the scale `j` in a cube
  of the scale `p` compensates.
-/

@[expose] public section

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies Cubes CubeGrid

variable {N : ℕ}

/-- **The sum over the domains of a base point** of numbers which are at most `e (1 + d(X))^4 e^{-κ d(X)}`. -/
theorem norm_sum_domains_le {n : ℕ} [NeZero n] {π c : CubeGrid n} {κ e : ℝ} (hκ : kappaC + 1 ≤ κ) (he : 0 ≤ e) {z : c.Idx} {s : Finset (Finset π.Idx)}
    (hs : ∀ X ∈ s, X ∈ Cubes.domains π.num ∧ z ∈ c.pointsIn (π.unionSites X)) {f : Finset π.Idx → ℂ}
    (hf : ∀ X ∈ s, ‖f X‖ ≤ e * (1 + π.linSize X) ^ 4 * Real.exp (-κ * π.linSize X)) : ‖∑ X ∈ s, f X‖ ≤ e * (24 * Real.exp 1 * PolymerGrid.D7) := by
  have hsum : ∑ X ∈ s, Real.exp (-(kappaC * π.linSize X)) ≤ PolymerGrid.D7 := by
    refine le_trans ?_ (π.sum_exp_neg_linSize_le_D7 le_rfl (π.cubeOf (c.centre z)))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun X hx => ?_) fun _ _ _ => (Real.exp_pos _).le
    exact Finset.mem_filter.2 ⟨(hs X hx).1, mem_unionSites.1 (mem_pointsIn.1 (hs X hx).2)⟩
  have he' : 0 ≤ e * (24 * Real.exp 1) := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum he').trans (le_of_eq (by ring)))
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun X hx => (hf X hx).trans ?_
  have hd : 0 ≤ π.linSize X := linSize_nonneg _
  have h1 := Real.pow_div_factorial_le_exp (1 + π.linSize X) (by linarith only [hd]) 4
  have h2 : (1 + π.linSize X) ^ 4 ≤ 24 * Real.exp (1 + π.linSize X) := by
    rw [div_le_iff₀ (by positivity)] at h1
    exact h1.trans (le_of_eq (by norm_num [Nat.factorial]; ring))
  rw [mul_assoc e, mul_assoc e]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_) he
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right hκ hd
  linarith only [h3]

/-- **The sum over the domains of a base point of the terms of a family which is regular along a class**, with their values at the trivial pair, without the regularity of the field. -/
theorem RegularFamily.IsRegularAlong.norm_sum_sub_trivial_le {n : ℕ} [NeZero n] {G : GaugeGroup N} {π c : CubeGrid n} {E : RegularFamily N π c} {𝔒 : PairSetsOver N π} {E₀ κ : ℝ}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ) (hκ : kappaC + 1 ≤ κ) (h₀ : 0 ≤ E₀) {z : c.Idx} {s : Finset (Finset π.Idx)} {q : ∀ X : Finset π.Idx, PairOn N (π.unionSites X)}
    (hs : ∀ X ∈ s, X ∈ Cubes.domains π.num ∧ z ∈ c.pointsIn (π.unionSites X) ∧ q X ∈ overPairs 𝔒 X ∧ PairOn.trivial ∈ overPairs 𝔒 X) :
    ‖∑ X ∈ s, (E X (q X) z - E X .trivial z)‖ ≤ 2 * E₀ * (24 * Real.exp 1 * PolymerGrid.D7) := by
  refine norm_sum_domains_le hκ (by linarith only [h₀]) (fun X hX => ⟨(hs X hX).1, (hs X hX).2.1⟩) fun X hX => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hs X hX
  have h5 : 1 ≤ (1 + π.linSize X) ^ 4 := one_le_pow₀ (by linarith only [linSize_nonneg X (g := π)])
  refine (norm_sub_le _ _).trans ((add_le_add (hE.norm_le X h1 z h2 _ h3) (hE.norm_le X h1 z h2 _ h4)).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [h₀]) h5) (Real.exp_pos _).le

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The terms of the second family of a scale `j` at one base point, at a field which is regular near it in the unit `a_p`, `p > j`** (Core `prop:lower-scale-chain`, "The second family", and
`lem:finer-sum`): the sum over the domains of the base point of the terms without their values at the trivial pair has the factor `L^{-4(p-j)}`.  The class contains the pairs of the quintuples near
the trivial pair (`exists_quint_mem_derivedOver`) and is closed under the gauge transformations. -/
theorem exists_norm_sum_second_le (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c Bt : ℝ), 0 < c ∧ 0 ≤ Bt ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {p : ℕ}, p + 1 ≤ C.k →
      ∀ (hp : p ≤ C.k) {j : ℕ}, 1 ≤ j → ∀ (hjp : j < p) {cg : CubeGrid C.size} {E : RegularFamily N (C.pi j (hjp.le.trans hp)) cg}
        {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom X) N)}
        {E₀ κ : ℝ}, 0 ≤ E₀ → kappaC + 1 ≤ κ → E.IsRegularAlong G (torusOver D (hjp.le.trans hp) 𝔒) E₀ κ →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → ∀ {w₀ : QWeights} {Λ : ℝ}, 0 ≤ Λ → w₀.Le N Λ →
      (∀ X ∈ Cubes.domains (C.pi j (hjp.le.trans hp)).num, ∀ P : QCoord hG D.toSeqDom, semZ hG D.toSeqDom (C.toTorus ((C.pi j (hjp.le.trans hp)).unionSites X)) j β w₀ P < 1 →
        (restrictPair D.toSeqDom (C.toTorus ((C.pi j (hjp.le.trans hp)).unionSites X)) (P.toQuint.cfg (aC D.toSeqDom)) (P.toQuint.second (aC D.toSeqDom) hG),
          restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (C.toTorus ((C.pi j (hjp.le.trans hp)).unionSites X))) 1) ∈ 𝔒 (C.toTorus ((C.pi j (hjp.le.trans hp)).unionSites X))) →
      (∀ Y, ∀ p ∈ 𝔒 Y, ∀ v : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, v x ∈ G.carrier) → (gaugePair D.toSeqDom v p.1, supportGauge p.2 v) ∈ 𝔒 Y) →
      ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size} {z : cg.Idx},
      (∀ q ∈ plaquettesIn (siteBox ((C.pi j (hjp.le.trans hp)).centre ((C.pi j (hjp.le.trans hp)).cubeOf (cg.centre z))) (14 * (C.M * C.L ^ p))),
        (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b' ∈ innerBondsIn (siteBox ((C.pi j (hjp.le.trans hp)).centre ((C.pi j (hjp.le.trans hp)).cubeOf (cg.centre z))) (14 * (C.M * C.L ^ p))),
        ‖current (C.spacing 0 : ℂ) hG U.toConfig b'.1 b'.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ {T : ℝ}, 0 < T → Bt * (C.M * α) ≤ T → α ≤ T → T ≤ 1 / 64 → ∀ {s : Finset (Finset (C.pi j (hjp.le.trans hp)).Idx)},
      (∀ X ∈ s, X ∈ Cubes.domains (C.pi j (hjp.le.trans hp)).num ∧ z ∈ cg.pointsIn ((C.pi j (hjp.le.trans hp)).unionSites X) ∧
        PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig ∈ overPairs (torusOver D (hjp.le.trans hp) 𝔒) X) →
      ‖∑ X ∈ s, (E X (PairOn.ofCurrent (C.spacing 0 : ℂ) hG _ U.toConfig) z - E X .trivial z)‖ ≤
        E₀ * (finerConst Λ (finerLam D.toSeqDom) T ((C.M : ℝ) / 2) / ((C.L : ℝ) ^ (p - j)) ^ 4) * (24 * Real.exp 1 * PolymerGrid.D7) := by
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_norm_finer_real_sub_le (N := N) hG hsimple hL
  refine ⟨m₀, c, Bt, hc, hBt, ?_⟩
  intro C hCL hM R _ D p hpk hp j h1j hjp cg E 𝔒 E₀ κ hE₀ hκ hE β hβ0 hβ1 w₀ Λ hΛ hw₀ hcl hgauge α hα hαc U z hplaq hcur T hT0 hT hαT hT1 s hs
  have hK : 0 ≤ finerConst Λ (finerLam D.toSeqDom) T ((C.M : ℝ) / 2) := finerConst_nonneg
  refine norm_sum_domains_le hκ (mul_nonneg hE₀ (div_nonneg hK (by positivity))) (fun X hX => ⟨(hs X hX).1, (hs X hX).2.1⟩) fun X hX => ?_
  obtain ⟨hXd, hz, hXU⟩ := hs X hX
  have hb : (C.pi j (hjp.le.trans hp)).cubeOf (cg.centre z) ∈ X := mem_unionSites.1 (mem_pointsIn.1 hz)
  have hdom : C.toTorus ((C.pi j (hjp.le.trans hp)).unionSites X) ⊆ gset D.toSeqDom j (enlargeIter 3 X) :=
    (Scales.toTorus_mono (unionSites_mono (subset_enlargeIter 3 X))).trans (gset_eq_toTorus D (hjp.le.trans hp) _).symm.subset
  have hsz : FinerIdx.size (S := D.toSeqDom) (hn := hp) ⟨⟨j, hjp.trans (Nat.lt_succ_self p)⟩, X⟩ = (C.pi j (hjp.le.trans hp)).linSize X := by
    refine (CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) hp ⟨j, hjp.trans (Nat.lt_succ_self p)⟩) (Cubes.mem_domains.1 hXd)).trans (Eq.trans ?_ (CubeGrid.linSize_eq_size _ (Cubes.mem_domains.1 hXd)).symm)
    congr 1
  have hf := hE.trivTerm (hG := hG) hComplex hXd hz (Y := gset D.toSeqDom j (enlargeIter 3 X)) hdom (β := β) (w := w₀) (hcl X hXd) (hgauge _)
  have hU := D.pairAt_current (hG := hG) ((C.pi j (hjp.le.trans hp)).unionSites X) U.toConfig
  rw [D.aC_toSeqDom] at hU
  have h1 := H C hCL hM D hpk hp (i := ⟨⟨j, hjp.trans (Nat.lt_succ_self p)⟩, X⟩) (Cubes.mem_domains.1 hXd) h1j hjp hb hα hαc hplaq hcur hT0 hT hαT hT1 hβ0 hβ1 hΛ hw₀ hf
    (by rw [Set.mem_ofPred_eq, D.aC_toSeqDom, hU]; exact hXU) (by rw [D.aC_toSeqDom, hU]; exact hE.norm_le X hXd z hz _ hXU)
  rw [D.aC_toSeqDom, hU, hsz] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end CoreLean.WilsonLoop

end
