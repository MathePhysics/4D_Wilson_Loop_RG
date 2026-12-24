module

public import CoreLean.SupW17

@[expose] public section

/-! # (W1) bound of `fac·G'^T_ω𝒟'` in the supremum norms

BALABAN_CORE.tex, l. 9917. The four cases of `SupW16` and `SupW17` combined (`supT_bound`): at a configuration with
frames of the cubes of the walk, the supremum of `fac·G'^T_ω𝒟'k` on the block of a point of `𝐁` in `□̃⁴` of the first
cube of the reversed walk is at most `B_tθ^{|ω|}𝔞_y^{p_𝒟'}Σ_{y' ∈ □̃⁴}e^{-δd_ω(y,y')}‖k‖_{∞,Δ(y')}`, the sum over the
points of `□̃⁴` of its last cube. The rate conditions for a difference (`(ρ - ε)/2`) follow from those without one
(`(ρ - 2ε)/2`), since `ε ≥ 0`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A difference of `diffSel` is `Dd` with the opposite flag. -/
lemma diffSel_some (U : Config N (SequenceAverages.N0 S)) (b : Bool) (μ : Fin 4) (f : Fine → Mat) :
    diffSel U (some (b, μ)) f = Dd (!b) U μ f := by
  cases b <;> rfl

omit [NeZero N] in
/-- `□̃⁴ ⊆ □̃⁹`. -/
lemma enl4_sub_enl9 {r : Cube S hM hR} {x : Fine} (h : x ∈ enl r (0 + 4)) : x ∈ enl r 9 := by
  have h4 : dist (S.ef x) (cubeC hM hR (q := r)) ≤ (((0 + 4 : ℕ) : ℝ) + 1) * sM S r.1 := h
  have := sM_pos (S := S) r.1
  show dist (S.ef x) (cubeC hM hR (q := r)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S r.1
  push_cast at h4 ⊢
  linarith

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **(W1) bound of `fac·G'^T_ω𝒟'` at a configuration with frames of the cubes of the walk.** -/
theorem supT_bound (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ} {α C₁ C₂ B c J δ Bt θ : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hJ0 : 0 ≤ J)
    (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J)
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδr : δ ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hθ : B * c ≤ θ) (hPI : B * c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) ≤ Bt * θ)
    (hPD : B * c * (J * S.L) ≤ Bt * θ) (hZI : max 0 (scalarValueCoeff S N (dsf0 S)) ≤ Bt) (hZD : J * S.L ≤ Bt)
    (𝒟' : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.1
      ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.2 + 4)) :
    (sourceKind (N := N) (S := S)).blk U (LinearMap.toContinuousLinearMap (supFac S 𝒟' •
        (scalarDirichletWalkTLinear hM hR hme heM hD U q l * diffSel U 𝒟')) f) y ≤
      Bt * θ ^ l.length * vectorBlockSpacing S y.1 ^ (supExp 𝒟') *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.1
            ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  have hε : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hds := dsf0_pos S
  have hρε1 : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hsum1 : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤ c := fun x =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (by linarith) (S.dF_nonneg _ _)))).trans (hsum x)
  have hδr1 : δ ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 := by linarith
  have hδρ : δ ≤ 7 / 8 * dsf0 S := by linarith
  have hfr_all : ∀ z ∈ q :: l, CubeFrame hM hR hme heM hD U α z := fun z hz => by
    obtain ⟨_, _, _, _, h⟩ := hFr z hz
    exact h
  obtain ⟨Vq, hUVq, hDataq, -, -⟩ := hFr q List.mem_cons_self
  rw [rev_last (wideDom_univ S) hq hc]
  refine (sourceKind_le_nrmB U _ y).trans ?_
  show nrmB S (supFac S 𝒟' • scalarDirichletWalkTLinear hM hR hme heM hD U q l (diffSel U 𝒟' f)) y ≤ _
  refine (nrmB_smul_le _ _ y).trans ?_
  rcases 𝒟' with _ | ⟨b', μ⟩
  · have e1 : ‖supFac S none‖ = SequenceAverages.a0 S ^ 2 := by
      rw [supFac, if_pos rfl]
      exact norm_a0_pow 2
    have e2 : supExp (none : Option (Bool × Fin 4)) = ((2 : ℕ) : ℤ) := rfl
    rw [e1, e2, zpow_natCast]
    change SequenceAverages.a0 S ^ 2 * nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q l f) y ≤ _
    rcases hl : l.reverse with _ | ⟨qn, m⟩
    · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
      subst hl0
      rw [rev_first_nil (wideDom_univ S) hq hc] at hy
      exact supT_case_nil_id hme heM hD hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hδ0 hδρ hZI U q hq hc
        (hfr_all q List.mem_cons_self) f y (enl4_sub_enl9 hy)
    · rw [rev_first (wideDom_univ S) hq hc hl] at hy
      have hml : ∀ r ∈ qn :: m, r ∈ q :: l := fun r hr =>
        List.mem_cons_of_mem q (List.mem_reverse.1 (by rw [hl]; exact hr))
      exact supT_case_cons_id hme heM hD hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef hρε hsum hδr hθ hPI U q qn
        l m hq hc hl (fun r hr => hfr_all r (hml r (List.mem_cons_of_mem qn hr)))
        (hfr_all qn (hml qn List.mem_cons_self)) (hfr_all q List.mem_cons_self) f y (enl4_sub_enl9 hy)
  · have e1 : ‖supFac S (some (b', μ))‖ = SequenceAverages.a0 S ^ 1 := by
      rw [supFac, if_neg (Option.some_ne_none _), pow_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (SequenceAverages.a0_pos S)]
    have e2 : supExp (some (b', μ)) = ((1 : ℕ) : ℤ) := rfl
    rw [e1, e2, zpow_natCast, diffSel_some]
    rcases hl : l.reverse with _ | ⟨qn, m⟩
    · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
      subst hl0
      rw [rev_first_nil (wideDom_univ S) hq hc] at hy
      exact supT_case_nil_D hme heM hD hM₃ hm he hR₀ hC₁ hLip hJ0 hJ hδ0 hδρ hZD U Vq q hq hc hUVq hDataq
        (!b') μ f y (enl4_sub_enl9 hy)
    · rw [rev_first (wideDom_univ S) hq hc hl] at hy
      have hml : ∀ r ∈ qn :: m, r ∈ q :: l := fun r hr =>
        List.mem_cons_of_mem q (List.mem_reverse.1 (by rw [hl]; exact hr))
      exact supT_case_cons_D hme heM hD hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef hJ0 hJ hρε1 hsum1 hδr1 hθ hPD
        U Vq q qn l m hq hc hl (fun r hr => hfr_all r (hml r (List.mem_cons_of_mem qn hr)))
        (hfr_all qn (hml qn List.mem_cons_self)) hUVq hDataq (!b') μ f y (enl4_sub_enl9 hy)

end CoreLean.WalkFamilies
