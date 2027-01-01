module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.LayerChains
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceBall
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary

/-!
# Functions on the points of the blocks along the weighted distance

A nonnegative function `F` on the points of the blocks which at the ends of every bond `c` of a layer satisfies
`F(c₊) ≤ q F(c₋) + m e^{κd'(x, c)}`, in both orders, and which is at most `m` at the block of `x`, is at most
`C m e^{κd'(x, z)}` at the block of `z`, if `q` is near `1` for the rate `κ`
(Core, `lem:collar-flow`, `eq:gauge-oscillation`, `eq:gauge-interpolation`).

The bound is shown at the site `z` with the largest value of `F(z) e^{-κd'(x, z)}`.  A path from `x` to
`z` of nearly the least weighted length has a site `v` with `|z - v|_∞ = 8L b(z)` and `d'(x, v) ≤ d'(x, z) - 4`,
and the blocks of `v` and `z` are joined by a bounded number of bonds of the layers.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_siteDist_add_siteDist_le`: a site on a path across the boundary of a set.
* `CoreLean.WilsonLoop.DomainSeq.exists_le_mul_exp_siteDist`: the bound of `F`.

## References

* Core `lem:collar-flow`, `lem:distance`, `def:distance`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open MeasureTheory Lattices SmallFieldBlocks

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **A site on a path across the boundary of a set**: for a site `x` of a set `A` and a site `y` outside there
is a site `v` outside `A`, next to a site of `A`, with `d(x, v) + d(v, y) ≤ d(x, y) + 4`. -/
theorem exists_siteDist_add_siteDist_le {A : Finset (Site S.size)} {x y : Site S.size}
    (hx : x ∈ A) (hy : y ∉ A) :
    ∃ v ∉ A, (∃ u ∈ A, Blocks.dinf u v ≤ 1) ∧
      D.siteDist x v + D.siteDist v y ≤ D.siteDist x y + 4 := by
  classical
  have he₀ : 0 < eta S.L S.k := eta_pos S.L_pos
  let T : Summation.ContSeq (ellT S.L S.mT) := D.toSeqDom.toContSeq
  have ha : T.D.a 0 = eta S.L S.k := by
    rw [show T.D.a 0 = sp S.L S.k 0 from D.toSeqDom.D_a 0, sp_eq_natCast_mul_eta]
    simp
  have hd (u v : Site S.size) :
      ENNReal.ofReal (D.siteDist u v) = wdist T.D (S.emb u) (S.emb v) := by
    rw [siteDist_eq_toReal_wdist]
    exact ENNReal.ofReal_toReal (wdist_ne_top _ _ _)
  obtain ⟨F, hF⟩ : ∃ F : Finset (Site S.size),
      F = Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, Blocks.dinf u v ≤ 1 := ⟨_, rfl⟩
  have hpath (P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y)) :
      ∃ v ∈ F, ENNReal.ofReal (D.siteDist x v + D.siteDist v y) ≤
        wlen T.D P.γ 0 P.T + ENNReal.ofReal 4 := by
    obtain ⟨t, ht, u, hu, v, hv, huv, hvt⟩ := Scales.exists_mem_Δ_of_path hx hy P
    refine ⟨v, by rw [hF]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, u, hu, huv⟩, ?_⟩
    have hnear : wdist T.D (projT (ellT S.L S.mT) (P.γ t)) (S.emb v) ≤ ENNReal.ofReal 2 := by
      refine (wdist_le _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ha, inv_mul_le_iff₀ he₀]
      rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hvt
      refine (Finset.sum_le_sum fun ν _ ↦ (norm_le_pi_norm
        (projT (ellT S.L S.mT) (P.γ t) - S.emb v) ν).trans hvt).trans_eq ?_
      simp
      ring
    have h₁ : wdist T.D (S.emb x) (projT (ellT S.L S.mT) (P.γ t)) ≤ wlen T.D P.γ 0 t :=
      iInf_le _ (P.restr t ht.1)
    have h₂ : wdist T.D (projT (ellT S.L S.mT) (P.γ t)) (S.emb y) ≤ wlen T.D P.γ t P.T := by
      let Q : TPath (ellT S.L S.mT) (projT (ellT S.L S.mT) (P.γ t)) (S.emb y) :=
        { T := P.T - t
          T_nonneg := sub_nonneg.2 ht.2
          γ := fun s ↦ P.γ (s + t)
          K := P.K
          lip := by
            refine LipschitzWith.of_dist_le_mul fun s s' ↦ ?_
            refine (P.lip.dist_le_mul _ _).trans_eq ?_
            rw [dist_add_right]
          start := by rw [zero_add]
          stop := by rw [sub_add_cancel]; exact P.stop }
      refine (iInf_le _ Q).trans_eq ?_
      have h₃ (s : ℝ) : wIntegrand T.D Q.γ s = wIntegrand T.D P.γ (s + t) := by
        unfold wIntegrand
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have h₄ := deriv_comp_add_const (fun s ↦ P.γ s ν) t s
        change ‖deriv (fun s ↦ P.γ (s + t) ν) s‖ₑ = _
        rw [h₄]
      have h₅ := lintegral_Icc_shift (fun s ↦ wIntegrand T.D P.γ (s + t)) t P.T t
      simp only [sub_add_cancel, sub_self] at h₅
      unfold wlen
      simp only [h₃]
      exact h₅.symm
    have h₃ : ENNReal.ofReal (D.siteDist x v) ≤ wlen T.D P.γ 0 t + ENNReal.ofReal 2 := by
      rw [hd]; exact (wdist_triangle _ _ _ _).trans (add_le_add h₁ hnear)
    have h₄ : ENNReal.ofReal (D.siteDist v y) ≤ ENNReal.ofReal 2 + wlen T.D P.γ t P.T := by
      rw [hd]
      refine (wdist_triangle _ _ (projT (ellT S.L S.mT) (P.γ t)) _).trans (add_le_add ?_ h₂)
      rw [wdist_comm]; exact hnear
    rw [ENNReal.ofReal_add (D.siteDist_nonneg _ _) (D.siteDist_nonneg _ _)]
    refine (add_le_add h₃ h₄).trans_eq ?_
    rw [← wlen_add T.D P.γ ht.1 ht.2, show (4 : ℝ) = 2 + 2 by norm_num,
      ENNReal.ofReal_add zero_le_two zero_le_two]
    ring
  obtain ⟨P₀⟩ : Nonempty (TPath (ellT S.L S.mT) (S.emb x) (S.emb y)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact wdist_ne_top T.D (S.emb x) (S.emb y) (iInf_of_empty _)
  obtain ⟨v₀, hv₀, -⟩ := hpath P₀
  obtain ⟨v, hv, hmin⟩ := F.exists_min_image (fun v ↦ D.siteDist x v + D.siteDist v y) ⟨v₀, hv₀⟩
  have hv' := hv
  rw [hF] at hv'
  refine ⟨v, (Finset.mem_filter.1 hv').2.1, (Finset.mem_filter.1 hv').2.2, ?_⟩
  have h : ENNReal.ofReal (D.siteDist x v + D.siteDist v y) ≤ ENNReal.ofReal (D.siteDist x y) +
      ENNReal.ofReal 4 := by
    rw [hd x y, wdist, ENNReal.iInf_add]
    refine le_iInf fun P ↦ ?_
    obtain ⟨v', hv', h'⟩ := hpath P
    exact (ENNReal.ofReal_le_ofReal (hmin v' hv')).trans h'
  rw [← ENNReal.ofReal_add (D.siteDist_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 4)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (D.siteDist_nonneg _ _) (by norm_num))).1 h

/-- **A function on the points of the blocks along the weighted distance** (Core, `lem:collar-flow`,
`eq:gauge-interpolation`).  For every block size `L` there is a number `n` with the following property.  Let
`n ≤ R L^e`, let `κ > 0` and `q ≥ 1` with `qⁿ ≤ e^κ`, and let `F ≥ 0` be a function with `F ≤ m` at the point of
the block of `x` and `F(y') ≤ q F(y) + m e^{κd(x, c₋)}` for the two ends `y`, `y'` of every bond `c` of a layer, in both
orders.  Then `F ≤ C m e^{κd(x, z)}` at the point of the block of every site `z`, with the number
`C = (n + 1) e^{κ(n + 1)} / (1 - e^{-3κ})`. -/
theorem exists_le_mul_exp_siteDist (L : ℕ) :
    ∃ n : ℕ, ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R),
      S.L = L → n ≤ R * S.L ^ e → ∀ {κ q m : ℝ}, 0 < κ → 1 ≤ q → q ^ n ≤ Real.exp κ → 0 ≤ m →
      ∀ {F : Site S.size → ℝ}, (∀ y, 0 ≤ F y) → ∀ {x : Site S.size}, F (bc D.toDomSeq x) ≤ m →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
        F ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤ q * F ((S.cells i hi).centre b.2) +
            m * Real.exp (κ * D.siteDist x ((S.cells i hi).centre b.2)) ∧
        F ((S.cells i hi).centre b.2) ≤ q * F ((S.cells i hi).centre (b.2 + unit _ b.1)) +
            m * Real.exp (κ * D.siteDist x ((S.cells i hi).centre b.2))) →
      ∀ z, F (bc D.toDomSeq z) ≤
        (n + 1) * Real.exp (κ * (n + 1)) / (1 - Real.exp (-(3 * κ))) * m * Real.exp (κ * D.siteDist x z) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8 * L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + 2 + 3 * L ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * (K * L + 1) * (2 * L + 1) + 4 * (c + 1) * L := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  intro S e he R _ D hSL hnR κ q m hκ hq hqn hm F hF x hFx hbond z
  subst hSL
  have hL := S.L_pos
  have hcn : (c + 1) * S.L ≤ n := by
    rw [hn]
    have h₁ : 4 * (c + 1) * S.L = 4 * ((c + 1) * S.L) := by ring
    omega
  have hcR : (c + 1) * S.L ≤ R * S.L ^ e := hcn.trans hnR
  have hKR : (K + 2) * S.L ≤ R * S.L ^ e :=
    (Nat.mul_le_mul_right S.L (by omega : K + 2 ≤ c + 1)).trans hcR
  have hKR' : K ≤ R * S.L ^ e := (by omega : K ≤ c + 1).trans ((Nat.le_mul_of_pos_right _ hL).trans hcR)
  have hNn : 4 * (K * S.L + 1) * (2 * S.L + 1) ≤ n := by omega
  have hcn' : (4 * c * S.L : ℝ) ≤ n := by
    have h₁ : 4 * c * S.L ≤ 4 * (c + 1) * S.L := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h₁.trans (by omega : 4 * (c + 1) * S.L ≤ n)
  have hκ₀ := hκ.le
  -- one step near a site
  have hstep {z v : Site S.size} (h : Blocks.dinf z v ≤ K * S.L ^ D.toDomSeq.sc z) :
      F (bc D.toDomSeq z) ≤ Real.exp κ * (F (bc D.toDomSeq v) +
        n * (m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z)))) := by
    obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z)) := ⟨_, rfl⟩
    have hm'₀ : 0 ≤ m' := by rw [hm']; positivity
    rw [← hm']
    have h₁ := (D.isLayerChain_bc_of_dinf_le (K := K)
      (P := fun w ↦ Blocks.dinf z w ≤ c * S.L ^ D.toDomSeq.sc z) hKR h (fun w hw ↦ by
        rw [hc]; exact hw)).symm.mono_length hNn
    have hexp {w : Site S.size} (hw : Blocks.dinf z w ≤ c * S.L ^ D.toDomSeq.sc z) :
        m * Real.exp (κ * D.siteDist x w) ≤ m' := by
      rw [hm', ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hm
      have h₂ := D.siteDist_le_of_dinf_le (c := c) hcR hw
      have h₃ := D.siteDist_triangle x z w
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₂, h₃, hcn']) hκ₀
    have h₂ := h₁.le_pow_mul hq hm'₀ hF (fun y y' hyy' ↦ by
      obtain ⟨h₃, h₄, i, hi, b, hb, h₅⟩ := hyy'
      obtain ⟨h₆, h₇⟩ := hbond i hi b hb
      rcases h₅ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h₆.trans (add_le_add le_rfl (hexp h₃))
      · exact h₇.trans (add_le_add le_rfl (hexp h₄)))
    exact h₂.trans (mul_le_mul_of_nonneg_right hqn
      (add_nonneg (hF _) (mul_nonneg (Nat.cast_nonneg n) hm'₀)))
  -- the site of the largest quotient
  obtain ⟨z₀, -, hz₀⟩ := (Finset.univ : Finset (Site S.size)).exists_max_image
    (fun z ↦ F (bc D.toDomSeq z) * Real.exp (-(κ * D.siteDist x z))) ⟨x, Finset.mem_univ x⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = F (bc D.toDomSeq z₀) * Real.exp (-(κ * D.siteDist x z₀)) := ⟨_, rfl⟩
  have hMz (w : Site S.size) : F (bc D.toDomSeq w) ≤ M * Real.exp (κ * D.siteDist x w) := by
    have h₁ := hz₀ w (Finset.mem_univ w)
    rw [← hM] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (κ * D.siteDist x w)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h₂
  have hM₀ : 0 ≤ M := by rw [hM]; exact mul_nonneg (hF _) (Real.exp_pos _).le
  have hMe : M * Real.exp (κ * D.siteDist x z₀) = F (bc D.toDomSeq z₀) := by
    rw [hM, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hr : Real.exp (-(3 * κ)) < 1 := Real.exp_lt_one_iff.2 (by linarith only [hκ])
  have hE : Real.exp (κ * (n + 1)) = Real.exp κ * Real.exp (κ * n) := by
    rw [← Real.exp_add]; congr 1; ring
  -- the largest quotient
  have hmain : M * (1 - Real.exp (-(3 * κ))) ≤ (n + 1) * Real.exp (κ * (n + 1)) * m := by
    have hpos := Real.exp_pos (κ * D.siteDist x z₀)
    refine le_of_mul_le_mul_right ?_ hpos
    have hX : (n + 1 : ℝ) * Real.exp (κ * (n + 1)) * m * Real.exp (κ * D.siteDist x z₀) =
        Real.exp κ * (m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z₀)) +
          n * (m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z₀)))) := by rw [hE]; ring
    rw [hX, mul_sub, mul_one, sub_mul, hMe]
    have hm₁ : m ≤ m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z₀)) := by
      refine le_mul_of_one_le_right hm ?_
      rw [← Real.exp_add]
      exact Real.one_le_exp (add_nonneg (by positivity) (mul_nonneg hκ₀ (D.siteDist_nonneg _ _)))
    have hκe := Real.exp_pos κ
    by_cases hx : Blocks.dinf x z₀ ≤ K * S.L ^ D.toDomSeq.sc z₀
    · have h₁ := hstep (z := z₀) (v := x) ((Blocks.dinf_comm z₀ x).trans_le hx)
      have h₂ : 0 ≤ M * Real.exp (-(3 * κ)) * Real.exp (κ * D.siteDist x z₀) := by positivity
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add (hFx.trans hm₁)
        (le_refl (n * (m * (Real.exp (κ * n) * Real.exp (κ * D.siteDist x z₀)))))) hκe.le
      linarith only [h₁, h₂, h₃]
    · -- a site between `x` and `z₀`
      obtain ⟨v, hv, ⟨u, hu, huv⟩, hdv⟩ := D.exists_siteDist_add_siteDist_le
        (A := {w | ¬ Blocks.dinf w z₀ ≤ K * S.L ^ D.toDomSeq.sc z₀}) (x := x) (y := z₀)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
        (fun h ↦ (Finset.mem_filter.1 h).2 (by rw [Blocks.dinf_self]; exact Nat.zero_le _))
      have hu' := (Finset.mem_filter.1 hu).2
      have hv' : Blocks.dinf v z₀ ≤ K * S.L ^ D.toDomSeq.sc z₀ := by
        by_contra h
        exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have hvr : K * S.L ^ D.toDomSeq.sc z₀ ≤ Blocks.dinf v z₀ := by
        have h₁ := Blocks.dinf_triangle u v z₀
        omega
      have h₈ : (8 : ℝ) ≤ D.siteDist v z₀ := by
        have h₁ := D.div_pow_le_siteDist_of_ball (m := D.toDomSeq.sc z₀ + 1)
          (r := K * S.L ^ D.toDomSeq.sc z₀) (x := v) (y := z₀) (fun w hw hwΩ ↦ by
            have h₂ := (D.toDomSeq.mem_iff w _).1 (D.mem_toDomSeq_Ω.2 hwΩ)
            have h₃ : D.toDomSeq.sc w ≤ D.toDomSeq.sc z₀ + 1 := by
              refine D.toDomSeq.sc_le_succ_of_dinf_le (by rw [D.toDomSeq_RM]; positivity) ?_
              rw [D.toDomSeq_RM]
              exact_mod_cast hw.trans (Nat.mul_le_mul_right _ hKR')
            omega) hvr
        refine le_trans (le_of_eq ?_) h₁
        have h₂ : (0 : ℝ) < S.L := by exact_mod_cast hL
        rw [hK, eq_div_iff (pow_pos h₂ _).ne']; push_cast
        ring
      have h₁ := hstep (z := z₀) (v := v) ((Blocks.dinf_comm z₀ v).trans_le hv')
      have h₂ : F (bc D.toDomSeq v) ≤
          M * (Real.exp (-(4 * κ)) * Real.exp (κ * D.siteDist x z₀)) := by
        refine (hMz v).trans (mul_le_mul_of_nonneg_left ?_ hM₀)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h₃ := mul_le_mul_of_nonneg_left (by linarith only [h₈, hdv] :
          D.siteDist x v ≤ D.siteDist x z₀ - 4) hκ₀
        linarith only [h₃]
      have h₃ : Real.exp κ * (M * (Real.exp (-(4 * κ)) * Real.exp (κ * D.siteDist x z₀))) =
          M * Real.exp (-(3 * κ)) * Real.exp (κ * D.siteDist x z₀) := by
        have h₄ : Real.exp (-(3 * κ)) = Real.exp κ * Real.exp (-(4 * κ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h₄]; ring
      have h₄ := mul_le_mul_of_nonneg_left h₂ hκe.le
      have h₅ := mul_nonneg hκe.le (hm.trans hm₁)
      rw [h₃] at h₄
      rw [mul_add] at h₁ ⊢
      linarith only [h₁, h₄, h₅]
  refine (hMz z).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.2 hr)).2 hmain

end CoreLean.WilsonLoop.DomainSeq

end

end
