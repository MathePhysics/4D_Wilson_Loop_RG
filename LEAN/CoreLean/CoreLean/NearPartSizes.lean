module

public import CoreLean.NearDataDeriv

@[expose] public section

/-! # `lem:near-part-space`: the sizes of the data at every bond

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The sizes of the data": "for complex `ε` with
`|ε| ⩽ ρ_d/(16Lα'₂)` let `𝐀_ε ≔ t𝐀₀ + εδ𝐀` … the data `B(𝐀_ε)(c)` is defined, holomorphic in `ε`, and … at most
`2C'_3a_i‖A(𝐀_ε)‖ ⩽ 1/4`. At `ε = 0` this gives `‖B(t)‖_∞ ⩽ 8LC'_3C_{17}α_*`, and Cauchy's estimate on the disc gives
`‖δB(t)‖_∞ ⩽ 4Lα'₂/ρ_d`."

Here the disc is `|ε| < ρ = (α + γ + α')/α'`, as in `near_data_derivative`, and the bounds at the points of the disc
are those of `nearB_bound`: `nearB_sizes` gives that `B` is holomorphic at `𝐀`, that `B(𝐀)` and `DB(𝐀)[δ𝐀]` have
values in `𝔤^c`, `‖B(𝐀)‖_∞ ⩽ K(α + γ)`, and `‖DB(𝐀)[δ𝐀]‖_∞ ⩽ Kα'`. The values of the derivative lie in the closed
subspace `𝔤^c` because the difference quotients of `ε ↦ B(𝐀 + εδ𝐀)(c)` do (`deriv_mem_of_eventually`). -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The derivative of a function with values in a closed subspace near `0` lies in the subspace. -/
lemma deriv_mem_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Submodule ℂ E)
    (hK : IsClosed (K : Set E)) {f : ℂ → E} {f' : E} (hf : HasDerivAt f f' 0) (hev : ∀ᶠ ε in 𝓝 (0 : ℂ), f ε ∈ K) :
    f' ∈ K := by
  have ht := hf.tendsto_slope
  refine hK.mem_of_tendsto ht ?_
  have h0 : f 0 ∈ K := hev.self_of_nhds
  filter_upwards [nhdsWithin_le_nhds hev] with ε hε
  rw [slope_def_module]
  exact K.smul_mem _ (K.sub_mem hε h0)

/-- **The sizes of `B(𝐀)` and `DB(𝐀)[δ𝐀]` at every bond** (see the module documentation). -/
theorem nearB_sizes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) (β : ℝ) :
    ∃ c₀ K₀ : ℝ, 0 < c₀ ∧ 0 ≤ K₀ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c₀ →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α' →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α' →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α' →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      DifferentiableAt ℂ (nearB Q n k j hj h) A ∧ (∀ cb, nearB Q n k j hj h A cb ∈ G.lieC) ∧
        ‖nearB Q n k j hj h A‖ ≤ K₀ * (α + γ) ∧
        (∀ cb, fderiv ℂ (nearB Q n k j hj h) A δA cb ∈ G.lieC) ∧
        ‖fderiv ℂ (nearB Q n k j hj h) A δA‖ ≤ K₀ * α' := by
  obtain ⟨c_an, hc_an, hAn⟩ := nearB_pair_analyticAt G hG hGc h₀ hh
  obtain ⟨c_b, K_b, hc_b, hK_b, hB⟩ := nearB_bound G hG hGc h₀ hh
  set L : ℝ := 2 * h₀ + 1 with hLdef
  have hL : 0 < L := by positivity
  have hlog := Real.log_pos one_lt_two
  set c₀ : ℝ := min (1 / 896) (min (c_an / (28 * L)) (min (c_b / (28 * L)) (Real.log 2 / (56 * L * (K_b + 1)))))
    with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨c₀, 28 * K_b * L, hc₀0, by positivity, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A δA hAl hδl hhl α γ α' hγ hα' hα'α hαγ hA0 hA1 hA2 hd0 hd1 hd2
    hland
  have hSL : (S.L : ℝ) = L := by rw [hLdef, L_eq S, hSh]; push_cast; ring
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hα : 0 < α := hα'.trans_le hα'α
  have hc1 : c₀ ≤ 1 / 896 := min_le_left _ _
  have hc2 : c₀ ≤ c_an / (28 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c₀ ≤ c_b / (28 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c₀ ≤ Real.log 2 / (56 * L * (K_b + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the radius of the disc
  set ρ : ℝ := (α + γ + α') / α' with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρα : ρ * α' = α + γ + α' := by rw [hρ]; field_simp
  have h28 : ∀ ε ∈ ball (0 : ℂ) ρ, 9 * (α + ‖ε‖ * α') + γ ≤ 28 * (α + γ) := fun ε hε => by
    rw [mem_ball, dist_zero_right] at hε
    have : ‖ε‖ * α' ≤ α + γ + α' := by nlinarith only [hε, hα', hρα]
    nlinarith only [this, hα'α, hγ, hα]
  -- the hypotheses of `nearB_bound` and of the holomorphy on the disc
  have hdisc : ∀ ε ∈ ball (0 : ℂ) ρ,
      DifferentiableAt ℂ (nearB Q n k j hj h) (A + ε • δA) ∧
        (∀ cb, nearB Q n k j hj h (A + ε • δA) cb ∈ G.lieC) ∧
        ‖nearB Q n k j hj h (A + ε • δA)‖ ≤ K_b * ((S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ)) := fun ε hε => by
    obtain ⟨l1, -, -, l4⟩ := field_line S hG (cube0 S n k) n β A δA hα.le hα'.le hA0 hA1 hA2 hd0 hd1 hd2 hAl hδl ε
    have hpos : 0 < α + ‖ε‖ * α' := by positivity
    have h9 := h28 ε hε
    have h32 : 32 * (9 * (α + ‖ε‖ * α') + γ) ≤ 1 := by nlinarith only [h9, hc1, hαγ]
    have hLc : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_an := by
      rw [hSL]
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
            mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
        _ ≤ L * (28 * (c_an / (28 * L))) := by gcongr
        _ = c_an := by field_simp
    have hLb : (S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ) ≤ c_b := by
      rw [hSL]
      calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
            mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
        _ ≤ L * (28 * (c_b / (28 * L))) := by gcongr
        _ = c_b := by field_simp
    have hKb : K_b * ((S.L : ℝ) * (9 * (α + ‖ε‖ * α') + γ)) < Real.log 2 := by
      rw [hSL]
      have e1 : L * (9 * (α + ‖ε‖ * α') + γ) ≤ Real.log 2 / (2 * (K_b + 1)) := by
        calc L * (9 * (α + ‖ε‖ * α') + γ) ≤ L * (28 * c₀) :=
              mul_le_mul_of_nonneg_left (h9.trans (by linarith only [hαγ])) hL.le
          _ ≤ L * (28 * (Real.log 2 / (56 * L * (K_b + 1)))) := by gcongr
          _ = Real.log 2 / (2 * (K_b + 1)) := by field_simp; ring
      have e2 : K_b * (Real.log 2 / (2 * (K_b + 1))) < Real.log 2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith only [hlog, hK_b]
      calc K_b * (L * (9 * (α + ‖ε‖ * α') + γ)) ≤ K_b * (Real.log 2 / (2 * (K_b + 1))) :=
            mul_le_mul_of_nonneg_left e1 hK_b
        _ < Real.log 2 := e2
    obtain ⟨hdef, hnorm, hmem⟩ := hB S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h (A + ε • δA) γ (α + ‖ε‖ * α') hγ hpos
      h32 hLb hKb l4 hhl hland l1
    have hbond : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        sp S.L S.k n * ‖(A + ε • δA) μ x‖ ≤ α + ‖ε‖ * α' := fun μ x hx =>
      (mul_le_mul_of_nonneg_left (norm_le_sup1On S (A + ε • δA) hx) hspn.le).trans l1
    have hP := hAn S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h (A + ε • δA) γ (α + ‖ε‖ * α') hγ hpos h32 hLc l4 hhl
      hland hbond hdef
    exact ⟨(hP.comp (analyticAt_const.prod analyticAt_id)).differentiableAt, hmem, hnorm⟩
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  obtain ⟨hd0', hm0, hn0⟩ := hdisc 0 hb0
  simp only [zero_smul, add_zero, norm_zero, zero_mul] at hd0' hm0 hn0
  -- the bound at every point of the disc
  have hKdisc : ∀ ε ∈ ball (0 : ℂ) ρ, ‖nearB Q n k j hj h (A + ε • δA)‖ ≤ 28 * K_b * L * (α + γ) := fun ε hε => by
    refine (hdisc ε hε).2.2.trans ?_
    rw [hSL]
    have := h28 ε hε
    calc K_b * (L * (9 * (α + ‖ε‖ * α') + γ)) ≤ K_b * (L * (28 * (α + γ))) := by gcongr
      _ = 28 * K_b * L * (α + γ) := by ring
  -- the derivative along the line
  have hline : HasDerivAt (fun ε : ℂ => nearB Q n k j hj h (A + ε • δA)) (fderiv ℂ (nearB Q n k j hj h) A δA) 0 := by
    have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
    have h2 : HasFDerivAt (nearB Q n k j hj h) (fderiv ℂ (nearB Q n k j hj h) A) (A + (0 : ℂ) • δA) := by
      simpa using hd0'.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hclosed : IsClosed ((G.lieCSubmodule hG : Submodule ℂ Mat) : Set Mat) :=
    Submodule.isClosed_of_finiteDimensional _
  refine ⟨hd0', hm0, ?_, fun cb => ?_, ?_⟩
  · refine hn0.trans ?_
    rw [hSL]
    have h9 : 9 * α + γ ≤ 28 * (α + γ) := by linarith
    have hKL : 0 ≤ K_b * L := mul_nonneg hK_b hL.le
    nlinarith [mul_le_mul_of_nonneg_left h9 hKL]
  · refine deriv_mem_of_eventually (G.lieCSubmodule hG) hclosed (hasDerivAt_pi.1 hline cb) ?_
    filter_upwards [isOpen_ball.mem_nhds hb0] with ε hε
    exact (hdisc ε hε).2.1 cb
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    have hU : ∀ ε ∈ ball (0 : ℂ) ρ, ∀ i : Fin 1, (fun _ => A) i + ε • (fun _ => δA) i ∈
        {A' | DifferentiableAt ℂ (nearB Q n k j hj h) A'} := fun ε hε _ => (hdisc ε hε).1
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LBond (nearT S Q n k j hj) → Mat) →L[ℂ] Mat,
        Φ = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (nearT S Q n k j hj) => Mat) cb := ⟨_, rfl⟩
    have key := CauchyBanach.norm_comb_fderiv_le
      (F := fun A' => Φ (nearB Q n k j hj h A'))
      (U := {A' | DifferentiableAt ℂ (nearB Q n k j hj h) A'})
      (fun x hx => Φ.differentiableAt.comp x hx) (fun _ : Fin 1 => (1 : ℂ))
      (fun _ => A) (fun _ => δA) hρ0 hU (K := 28 * K_b * L * (α + γ)) (fun ε hε => by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
        rw [hΦ]
        exact (norm_le_pi_norm (nearB Q n k j hj h (A + ε • δA)) cb).trans (hKdisc ε hε))
    have hcomp : fderiv ℂ (fun A' => Φ (nearB Q n k j hj h A')) A = Φ.comp (fderiv ℂ (nearB Q n k j hj h) A) :=
      (Φ.hasFDerivAt.comp A hd0'.hasFDerivAt).fderiv
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul] at key
    rw [hcomp, ContinuousLinearMap.comp_apply, hΦ, ContinuousLinearMap.proj_apply] at key
    refine key.trans ?_
    rw [div_le_iff₀ hρ0]
    have : 28 * K_b * L * (α + γ) ≤ 28 * K_b * L * (α + γ + α') := by
      have : 0 ≤ 28 * K_b * L := by positivity
      nlinarith only [this, hα']
    calc 28 * K_b * L * (α + γ) ≤ 28 * K_b * L * (α + γ + α') := this
      _ = 28 * K_b * L * α' * ρ := by rw [← hρα]; ring

end RetainedSmallField
end CoreLean

end
