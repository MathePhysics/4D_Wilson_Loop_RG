module

public import CoreLean.MW2e7
public import CoreLean.MW2f1

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the holomorphy (W2) of a term `Δ^{(2)}_κ`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv) (l. 10447): the term is holomorphic in the quadruple, because
`𝒯_κ` is ((W2) of its family), the second entry enters linearly, and `𝖢^{(2)}(·,·)(c)` is holomorphic in the configuration
at the bonds `c` with `c₋ ∈ □̃_0⁰` (the configuration is small on `□̃_0⁹`, so the cone conditions hold there,
`qgood1_small`, and `C2_background_analyticAt` applies). The output of `𝒯_κ` vanishes at the other bonds, so they do not
enter.
* `blocks_of_ball`: the blocks `Bʲ(y)`, `Bʲ(y + e_μ)` of a point `y` of `T^{(j)}` lie in the ball of the radius `2a_j`.
* `QGood1Small`, `qgood1_first`: the cone conditions at the bonds `c` with `c₋ ∈ □̃⁰` at a quadruple small on `□̃⁹`.
* `restrictL`, `secondRest_move`, `analyticAt_of_pairing`, `delta2w_pair_eq`, `deltaTerm_holo`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing WalkBridge WalkLocal
  PartitionUnity SFBounds Transports SmallFieldBlocks AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- **The blocks of a point of `T^{(j)}` and of its neighbour lie in the ball of the radius `2a_j`** about the point
(the step of `Qat_small_le`). -/
lemma blocks_of_ball {j : ℕ} (hj : j ≤ S.k) {y : Site (SequenceAverages.N0 S)} (hlat : Blocks.InLat S.L j y)
    (μ : Fin 4) {Q : Set (Site (SequenceAverages.N0 S))}
    (hball : ∀ x, dist (S.ef x) (S.ef y) ≤ 2 * sp S.L S.k j → x ∈ Q) :
    RetainedUnit.blockN S j (crd S j (S.ef y)) ⊆ Q ∧ RetainedUnit.blockN S j (crd S j (S.ef y) + unit _ μ) ⊆ Q := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hlp : RetainedGauge.levelPoint S j (crd S j (S.ef y)) = S.ef y :=
    RetainedGauge.levelPoint_crd S hj (S.ef_mem_TL_of hlat)
  refine ⟨fun x hx => hball x ?_, fun x hx => hball x ?_⟩
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S j (crd S j (S.ef y))) ≤ sp S.L S.k j / 2 := hx
    rw [hlp] at h1; linarith
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S j (crd S j (S.ef y) + unit _ μ)) ≤ sp S.L S.k j / 2 := hx
    have hofs : crd S j (S.ef y) + unit _ μ = LatticePaths.ofs (crd S j (S.ef y)) (Pi.single μ 1) := by
      have := LatticePaths.ofs_add_single (crd S j (S.ef y)) 0 μ 1
      rw [zero_add, LatticePaths.ofs_zero, one_smul] at this
      exact this.symm
    rw [hofs, RetainedGauge.levelPoint_ofs S hj, hlp] at h1
    have h2 : ‖(fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) * sp S.L S.k j :
        AddCircle (ellT S.L S.mT)))‖ ≤ sp S.L S.k j := by
      refine (pi_norm_le_iff_of_nonneg hsp.le).2 fun ν => ?_
      refine (Lattices.norm_coe_le _).trans ?_
      by_cases hν : ν = μ
      · subst hν; simp [abs_of_pos hsp]
      · simp [Pi.single_eq_of_ne hν, hsp.le]
    have h3 := dist_triangle (S.ef x) (S.ef y + fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
      sp S.L S.k j : AddCircle (ellT S.L S.mT))) (S.ef y)
    have h4 : dist (S.ef y + fun ν => ((((Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
        sp S.L S.k j : AddCircle (ellT S.L S.mT))) (S.ef y) ≤ sp S.L S.k j := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h2
    linarith

/-- **The cone conditions from the smallness** (the conclusion of `qgood1_small` on one sequence, with the number `c`). -/
def QGood1Small (G : GaugeGroup N) (S : SeqDom) (c : ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ S.k →
    ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
      {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
    RetainedUnit.SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
    ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)), RetainedUnit.blockN S n y ⊆ Q →
      RetainedUnit.blockN S n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS S) S.mT S.k U n μ y

/-- **The cone conditions at the bonds near a cube**: at a quadruple small on `□̃⁹` with `α + α₁ < c_E ≤ c_q`, the cone
conditions hold at every layer bond `c` with `c₋ ∈ □̃⁰` (`j(c) ≤ j(□) + 1`, and `Bʲ⁽ᶜ⁾(c₋)`, `Bʲ⁽ᶜ⁾(c₋ + e_μ)` lie in the
ball of the radius `2a_{j(c)} ≤ 2s_{j(□)}` about `c₋`, inside `□̃²`). -/
lemma qgood1_first {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {G : GaugeGroup N} {cq cE : ℝ} (hQG : QGood1Small G S cq)
    (hcE : cE ≤ cq) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N}
    (hΦ : Φ ∈ QSmall G cE 9 q) (c : LBond S) (hcm : cm c ∈ enl q 0) :
    SFCov.QGood1 (hS S) S.mT S.k Φ.U c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  obtain ⟨α, α₁, hα, hα₁, hαs, U0, B, hUB, hSW⟩ := hΦ
  have hsc : c.scale ≤ (q.1 : ℕ) + 1 := layer_scale_cube hD hM3 hRM2 hq c (by norm_num) hcm
  have hnk : c.scale ≤ S.k := c.property.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hspM : sp S.L S.k c.scale ≤ sM S q.1 := by
    have hsp : sp S.L S.k c.scale = (S.L : ℝ) ^ c.scale * SequenceAverages.a0 S := rfl
    rw [hsp]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hball : ∀ x, dist (S.ef x) (S.ef (cm c)) ≤ 2 * sp S.L S.k c.scale → x ∈ enl q 9 := fun x hx => by
    have hc0 : dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hcm
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have h1 := dist_triangle (S.ef x) (S.ef (cm c)) (cubeC hM hR (q := q))
    have hs := sM_pos (S := S) q.1
    push_cast at hc0 ⊢
    linarith
  obtain ⟨hb1, hb2⟩ := blocks_of_ball hnk (BlockFormDirichlet.LayerBump.initialFine_inLat S c) c.1.2.2 hball
  have h := hQG c.scale hnk hα hα₁ (hαs.le.trans hcE) hsc hSW Φ.U hUB c.1.2.2 _ hb1 hb2
  rwa [BlockFormDirichlet.LayerBump.ef_initialFine] at h

open Classical in
/-- The restriction `v ↦ (K, ψ, p)` restricted to `E`, as a linear map of the entries `(A', K, ψ, p)`. -/
def restrictL (E : Set (Site (SequenceAverages.N0 S))) :
    (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →ₗ[ℂ]
    (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) where
  toFun v := (fun μ ν x => if x ∈ E then v.2.1 μ ν x else 0, fun x => if x ∈ E then v.2.2.1 x else 0,
    fun μ x => if x ∈ E then v.2.2.2 μ x else 0)
  map_add' a b := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
    · by_cases hx : x ∈ E <;> simp [hx]
  map_smul' r a := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
    · by_cases hx : x ∈ E <;> simp [hx]

omit [NeZero N] in
lemma secondRest_move (E : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    secondRest E (Quad.move U v) = restrictL E v := rfl

/-- **A vector family is analytic if its pairings with a nondegenerate form are** (finite dimension). -/
lemma analyticAt_of_pairing {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    {f : E → V} {p₀ : E} (hf : ∀ v, AnalyticAt ℂ (fun p => B (f p) v) p₀) :
    AnalyticAt ℂ f p₀ := by
  let b := Module.finBasis ℂ V
  let db := B.dualBasis hB b
  have he (p : E) : f p = ∑ i, B (f p) (b i) • db i := by
    apply (B.toDual hB).injective
    apply b.ext
    intro j
    change B (f p) (b j) = B (∑ i, B (f p) (b i) • db i) (b j)
    have hd (i) : B (db i) (b j) = if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left hB b i j
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hSum : AnalyticAt ℂ (fun p => ∑ i, B (f p) (b i) • db i) p₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => (hf (b i)).smul analyticAt_const
  exact hSum.congr (Filter.Eventually.of_forall fun p => (he p).symm)

omit [NeZero N] in
/-- **The pairing of `Δ^{(2)}_wA`** with any `X`, without differentiability: the symmetrised form. -/
lemma delta2w_pair_eq (U : Config N (SequenceAverages.N0 S)) (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (A X : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 (aC S) (delta2w U w A) X = (2 : ℂ)⁻¹ * (2 * pairLB S N w (C2 S (fun _ => True) logM U A X) +
      2 * pairLB S N w (C2 S (fun _ => True) logM U X A)) := by
  rw [delta2w, symOp_spec]
  simp only [LinearMap.compr₂_apply, dataFunctional_eq]

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **(W2) holomorphy of a term** along `w ↦ (𝐔, K, ψ, p) = Quad.move U (v + φw)`, at an admissible `Quad.move U v`:
`𝒯_κ` is holomorphic there ((W2) of its family), the restricted second entry is linear, and `𝖢^{(2)}(·,·)(c)` is
holomorphic in the configuration at the bonds with `c₋ ∈ □̃_0⁰`, where the configuration is small. -/
theorem deltaTerm_holo (hM3 : 3 ≤ S.mM) (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) {G : GaugeGroup N} {cq : ℝ} (hQG : QGood1Small G S cq)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cq) (ω : RWalk hD RW) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    {KT : Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hvan : ∀ Φ s (c : LBond S), cm c ∉ enl ω.first.1 0 → KT Φ s c = 0)
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X (Quad.move U v))
    (hT : AnalyticAt ℂ (fun w => KT (Quad.move U (v + φ w))) 0) :
    AnalyticAt ℂ (fun w => deltaTerm ω KT (Quad.move U (v + φ w))) 0 := by
  classical
  set E := enl ω.last.1 (ω.last.2 + 4) with hE
  set P : W → Quad S N := fun w => Quad.move U (v + φ w) with hP
  have hP0 : P 0 = Quad.move U v := by simp [hP]
  have hq0 : (toDomainsDirichlet S hM hR hD).InD ω.first.1 := (ω.mem _ ω.first_mem).1
  have hΦ0 := qxt_first_small hfirst (ω.adm_cube hadm ω.first_mem)
  -- the entries `v + φw`, the configuration and the restricted second entry
  have h1 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
  have hB : AnalyticAt ℂ (fun w : W => (((SequenceAverages.a0 S : ℝ) : ℂ)) • (v + φ w).1) 0 :=
    (analyticAt_fst.comp h1).fun_const_smul
  have hU : ∀ i x, AnalyticAt ℂ (fun w => (((P w).U i x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
    fun i x => (RelativeAverage.moveC_analyticAt U _ i x).comp_of_eq hB rfl
  have hs : AnalyticAt ℂ (fun w => secondRest E (P w)) 0 :=
    ((LinearMap.toContinuousLinearMap (restrictL (N := N) E)).analyticAt _).comp_of_eq h1 rfl
  have hw : AnalyticAt ℂ (fun w => KT (P w) (secondRest E (P w))) 0 := SFAnalytic.clm_apply_analyticAt hT hs
  set wv : W → LBond S → Matrix (Fin N) (Fin N) ℂ := fun w => KT (P w) (secondRest E (P w)) with hwv
  -- `𝖢^{(2)}` at the bonds near the first cube
  have hC : ∀ (c : LBond S), cm c ∈ enl ω.first.1 0 → ∀ A B : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun w => C2 S (fun _ => True) logM (P w).U A B c) 0 := fun c hc A B => by
    have hg : SFCov.QGood1 (hS S) S.mT S.k (P 0).U c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
      rw [hP0]; exact qgood1_first hD hM3 hRM2 hQG hcE hq0 hΦ0 c hc
    exact WalkLocal.C2_background_analyticAt (fun w => (P w).U) hU hn c hg A B
  have hpair : ∀ A B : Form1 N (SequenceAverages.N0 S),
      AnalyticAt ℂ (fun w => pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U A B)) 0 := fun A B => by
    set ν : W → LBond S → Matrix (Fin N) (Fin N) ℂ := fun w c =>
      if cm c ∈ enl ω.first.1 0 then C2 S (fun _ => True) logM (P w).U A B c else 0 with hν
    have hνa : AnalyticAt ℂ ν 0 := analyticAt_pi_iff.2 fun c => by
      by_cases hc : cm c ∈ enl ω.first.1 0
      · simp only [hν, hc, ↓reduceIte]; exact hC c hc A B
      · simp only [hν, hc, ↓reduceIte]; exact analyticAt_const
    have he : ∀ w, pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U A B) = pairLB S N (wv w) (ν w) := by
      intro w
      simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : cm c ∈ enl ω.first.1 0
      · simp only [hν, hc, ↓reduceIte]
      · have h0 : wv w c = 0 := hvan (P w) _ c hc
        simp [h0, ntr]
    have ha : AnalyticAt ℂ (fun w => pairLB S N (wv w) (ν w)) 0 :=
      SFAnalytic.wpair_analyticAt (fun c : LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) hw hνa
    exact ha.congr (Filter.Eventually.of_forall fun w => (he w).symm)
  -- the operator from its values, the values from their pairings
  have hval : ∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun w => delta2w (P w).U (wv w) A) 0 := by
    intro A
    refine analyticAt_of_pairing (pairForm1 (aC S)) (pairForm1_nondegenerate (SequenceAverages.a0_pos S))
      fun X => ?_
    have he : ∀ w, pairForm1 (aC S) (delta2w (P w).U (wv w) A) X =
        (2 : ℂ)⁻¹ * (2 * pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U A X) +
          2 * pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U X A)) := fun w =>
      delta2w_pair_eq (P w).U (wv w) A X
    have ha : AnalyticAt ℂ (fun w => (2 : ℂ)⁻¹ * (2 * pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U A X) +
        2 * pairLB S N (wv w) (C2 S (fun _ => True) logM (P w).U X A))) 0 :=
      analyticAt_const.mul ((analyticAt_const.mul (hpair A X)).add (analyticAt_const.mul (hpair X A)))
    exact ha.congr (Filter.Eventually.of_forall fun w => (he w).symm)
  refine RetainedUnit.clm_analyticAt_of_apply fun A => ?_
  exact hval A

end WalkFamilies
end CoreLean

end
