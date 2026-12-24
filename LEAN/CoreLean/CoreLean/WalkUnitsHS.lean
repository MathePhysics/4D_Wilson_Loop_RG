/-
The Hölder bounds of `lem:walk-units`(ii) on the given sequence (BALABAN_CORE.tex, `lem:walk-cube`(ii), (iii)): from the frame
of the local sequence of a cube, with the trivial transports, to the given sequence, with the transports of `𝐔`.

* `pend_mem_plus`: the end of a non-empty path is the end of one of its bonds;
* `holderNorm_cmp_end`: `eq:unit-conversion` with the point of `Ω_i` near the end of the path at which the form does not
  vanish (the form `ζ·AU μ` is supported in `Δ̃(y)`, and `y` itself is a point of `Ω_{j(y)}`);
* `tilde_mem_cubeD`: the sites within `3a_{j(y)}` of a point `y` of `ptsQ` lie in the Dirichlet domain of the cube;
* `S_level_H`: for an operator at `𝐔` which is `Ad_u` of an operator at `V` applied to `Ad_u⁻¹μ` where `ζ ≠ 0`, the bound
  of the Hölder norm with the transports of `V^u` by `Σ_{z ∈ ptsQ} Ke^{-δd(y, z)}ν_z`, from the frame bounds for the
  sources supported in one block (block decomposition, `holderNorm_sum_le`, `holderNorm_gauge_unitary`).
-/
module

public import CoreLean.WalkUnitsH3
public import CoreLean.HolderCube
public import CoreLean.WalkUnitsL2S
public import CoreLean.WalkUnitsS
public import CoreLean.SFBlockCount
public import CoreLean.SFGaugeTransfer

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace Transports

open LatticePaths SFBox SFBox.SeqDomBox StraightExtension

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The end of a non-empty path is the end `b⁺` of one of its bonds. -/
lemma pend_mem_plus : ∀ (s : Site n) (γ : List (Bond n)), γ ≠ [] → ∃ b ∈ γ, pend s γ = b.plus
  | _, [], h => absurd rfl h
  | _, b :: γ, _ => by
      by_cases hγ : γ = []
      · subst hγ
        exact ⟨b, List.mem_cons_self, rfl⟩
      · obtain ⟨b', hb', e⟩ := pend_mem_plus b.plus γ hγ
        exact ⟨b', List.mem_cons_of_mem _ hb', e⟩
/-- **`eq:unit-conversion`, the point of `Ω_i` near the end of the path.** -/
theorem holderNorm_cmp_end (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (hX : RegField T X α₁) (hα0 : 0 ≤ α₁) (hα : 32 * T.L * α₁ ≤ 1)
    (hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {i : ℕ} (hi : i ≤ T.k)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f : Site (SequenceAverages.N0 T) → Mat) {F : ℝ} (hF : ∀ x, ‖f x‖ ≤ F)
    (hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ i →
      IsShortest x x' γ → f x' ≠ 0 →
        (∀ b ∈ γ, U.val b = ((cfgX X).gauge u).val b) ∧ ∃ z, T.ef z ∈ T.Ω i ∧ Blocks.dinf x' z ≤ T.L ^ i) :
    holderNorm T.L i U β (fun (_ : Unit) => f) ≤
      holderNorm T.L i ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => f) +
        12 * T.L * α₁ * F := by
  have hL : 0 < T.L := T.Lpos
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  set V := (SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u
  have hK : 0 ≤ 12 * (T.L : ℝ) * α₁ * F := by positivity
  have key : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ i →
      IsShortest x x' γ → ‖Ad (U.hol γ) (f x') - Ad (V.hol γ) (f x')‖ ≤
        ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * (12 * T.L * α₁ * F) := by
    intro x x' γ hne hd hγ
    have ht0 : 0 < (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i := by
      have := d1_pos hne; positivity
    have ht1 : (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hd
    have htb : (Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1
      rwa [Real.rpow_one] at this
    by_cases hf : f x' = 0
    · have hA0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
      rw [hf, hA0, hA0, sub_self, norm_zero]
      exact mul_nonneg (by positivity) hK
    obtain ⟨hag, z, hz, hxz⟩ := hpairs x x' γ hne hd hγ hf
    obtain ⟨hpath, hend, hglen⟩ := hγ
    have hne' : γ ≠ [] := by
      intro h0
      apply hne
      rw [h0] at hend
      exact hend
    obtain ⟨b, hb, eb⟩ := pend_mem_plus x γ hne'
    have hx'b : x' = b.plus := hend.symm.trans eb
    have h := gauge_transport T hX hα hRM hi U u hu hpath hag (by rw [hglen]; exact hd)
      (Or.inr ⟨b, hb, Or.inr hx'b⟩) hz hxz (f x')
    rw [hglen] at h
    calc _ ≤ 12 * T.L * α₁ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) * ‖f x'‖ := h
      _ ≤ 12 * T.L * α₁ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * F := by
          have h12 : 0 ≤ 12 * (T.L : ℝ) * α₁ := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left htb h12) (hF x') (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg hK)).2 fun c x x' γ hne hd hγ => ?_
  rw [term_le_iff hne hL]
  have h1 := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := V) (β := β) hL () hne hd hγ
  have h2 := key x x' γ hne hd hγ
  have e : Ad (U.hol γ) (f x') - f x = (Ad (V.hol γ) (f x') - f x) + (Ad (U.hol γ) (f x') - Ad (V.hol γ) (f x')) := by
    abel
  show ‖Ad (U.hol γ) (f x') - f x‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * holderNorm T.L i V β (fun (_ : Unit) => f) +
        ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * (12 * T.L * α₁ * F) := add_le_add h1 h2
    _ = _ := by ring

end Transports

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **The sites within `3a_{j(y)}` of a point `y` of `ptsQ` lie in the Dirichlet domain of the cube.** -/
lemma tilde_mem_cubeD (hM3 : 3 ≤ S.mM) {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (hx : (Blocks.dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y) : x ∈ cubeD (S := S) hM hR hq hme heM := by
  obtain ⟨-, x0, hx0, -⟩ := Finset.mem_filter.1 hy
  have h1 := near_of_ptsQ hM hR hq hM3 hy hx0
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsc := (ptsQ_scale hM hR hq hM3 hy).2
  have hx0y : (Blocks.dinf x0 y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    have hm := mem_blk_bc S x0
    rw [hx0] at hm
    exact dinf_lt_of_blk S hm
  have hxx0 : (Blocks.dinf x x0 : ℝ) ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    have t := Blocks.dinf_triangle x y x0
    have t' : (Blocks.dinf x x0 : ℝ) ≤ Blocks.dinf x y + Blocks.dinf y x0 := by exact_mod_cast t
    rw [Blocks.dinf_comm y x0] at t'
    linarith
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hLM9 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
    have h9 : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL hL (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ S.L)]
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hq0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  have hd : ‖S.ef x - S.ef x0‖ ≤ sM S q.1 := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), hsM]
    have h4 : (Blocks.dinf x x0 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      have : 4 * ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hq0
      linarith
    exact mul_le_mul_of_nonneg_right h4 heta.le
  have h2 := LocalSpec.dist_le_of_close hd h1
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  have hs := sM_pos (S := S) q.1
  push_cast at h0 ⊢
  linarith
/-- **From the frame of the local sequence to the given sequence, in the Hölder norms** (transports of `V^u`). -/
theorem S_level_H [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    {K δ β : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) {j : ℕ} {y : Site (SequenceAverages.N0 S)}
    (hAU : ∀ μ x, ζ x ≠ 0 →
      AU μ x = Ad (u x) (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x, ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, (∃ w, Blocks.dinf z w ≤ 1 ∧ hW S hM hR q w ≠ 0) → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        Transports.holderNorm S.L j (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV l x) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    Transports.holderNorm S.L j ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)).gauge u) β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set h := hW S hM hR q
  have hA0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
  -- the argument restricted to the sites within the distance `1` of the support of `h`
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if ∃ w, Blocks.dinf z w ≤ 1 ∧ h w ≠ 0 then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
  have hl : ∀ x, AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ) x = AV lam x :=
    fun x => hloc x _ _ fun z hz => by simp only [hlam, if_pos hz]
  have hfun : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) =
      (fun (_ : Unit) x => Ad (u x) (((ζ x : ℝ) : ℂ) • AV lam x)) := by
    funext _ x
    by_cases hz : ζ x = 0
    · simp only [hz, Complex.ofReal_zero, zero_smul, hA0]
    · rw [hAU μ x hz, hl x, Ad_smul]
  rw [hfun, SFBounds.holderNorm_gauge_unitary _ _ _ u hu]
  have hdec : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV lam x) =
      (fun (_ : Unit) x => ∑ z ∈ detB S.toDomSeq, ((ζ x : ℝ) : ℂ) • AV (blkPart S.toDomSeq z lam) x) := by
    funext _ x
    rw [← Finset.smul_sum]
    congr 1
    have e : AV lam = ∑ z ∈ detB S.toDomSeq, AV (blkPart S.toDomSeq z lam) := by
      conv_lhs => rw [← sum_blkPart S.toDomSeq lam]
      exact map_sum AV _ _
    rw [e, Finset.sum_apply]
  rw [hdec]
  refine (SFBounds.holderNorm_sum_le S _ _).trans ?_
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hnz : ∀ z x', blkPart S.toDomSeq z lam x' ≠ 0 →
      bc S.toDomSeq x' = z ∧ z ∈ ptsQ hM hR (q := q) ∧ hs (blkPart S.toDomSeq z lam x') = hs (μ x') := by
    intro z x' hne
    have hb : bc S.toDomSeq x' = z := by
      by_contra hb; apply hne; simp only [blkPart, if_neg hb]
    have hn : ∃ w, Blocks.dinf x' w ≤ 1 ∧ h w ≠ 0 := by
      by_contra hc; apply hne; simp only [blkPart, if_pos hb, hlam, if_neg hc]
    have hP : bc S.toDomSeq x' ∈ ptsQ hM hR (q := q) := by
      obtain ⟨w, hw1, hw2⟩ := hn
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩, x', rfl, w, ?_, hw2⟩
      exact (Blocks.dinf_comm w x').trans_le hw1
    refine ⟨hb, hb ▸ hP, ?_⟩
    simp only [blkPart, if_pos hb, hlam, if_pos hn]
    show hs (Ad (u x')⁻¹ (μ x')) = hs (μ x')
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (μ x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    exact e.symm
  have hpart : ∀ z ∈ detB S.toDomSeq,
      Transports.holderNorm S.L j (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV (blkPart S.toDomSeq z lam) x) ≤
        K * (Real.exp (-(δ * T.dF y z)) * Λ z) := by
    intro z hz
    by_cases hzP : z ∈ ptsQ hM hR (q := q)
    · have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      refine hframe z hzP _ (blkPart_supp S.toDomSeq hz lam) (ν z) (hν0 z) fun x' => ?_
      by_cases h0 : blkPart S.toDomSeq z lam x' = 0
      · rw [h0, SupportCont.hs_zero]; exact hν0 z
      · obtain ⟨hb, -, he⟩ := hnz z x' h0
        rw [he]; exact hν z hzP x' hb
    · have h0 : blkPart S.toDomSeq z lam = 0 := by
        funext x'
        by_contra hne
        exact hzP (hnz z x' hne).2.1
      rw [h0, map_zero]
      have hΛz : Λ z = 0 := by simp only [hΛdef]; exact if_neg hzP
      rw [hΛz, mul_zero, mul_zero]
      refine (Transports.holderNorm_le_iff le_rfl).2 fun c x x' γ hne hd hγ => ?_
      simp only [Pi.zero_apply, smul_zero, hA0, sub_self, norm_zero, mul_zero, le_refl]
  refine (Finset.sum_le_sum hpart).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    (sum_conv (S := S) (detB S.toDomSeq) (ptsQ hM hR (q := q)) K hK (fun z => Real.exp (-(δ * T.dF y z)))
      (fun z => Real.exp (-(δ * S.dF y z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_)
  · simp only [hΛdef]
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
    exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

end WalkLocal
end CoreLean

end
