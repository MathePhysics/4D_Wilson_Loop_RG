/-
The geometry of the points `y'` for `lem:walk-units`(iii) on the given sequence (BALABAN_CORE.tex, `lem:walk-cube`(i),
(ii)): a source supported in `Δ̃(y')` enters a factor of the cube `□` only if `Δ̃(y')` meets the sites within the
distance `1` of the support of `h_□`; for these points the sites within `3a_{j(y')}` of `y'` lie within `3sM` of the
centre, where the local sequence of `□` agrees with the given one.

* `holderNorm_cmp_end2`: the second inequality of `eq:unit-conversion`, the point of `Ω_i` near the end of the path;
* `ptsQt`, `near_of_ptsQt`, `ptsQt_T` (`y'` is a point of the local sequence with the same scale), `ptsQt_cubeD`;
* `hmulD_zero_of_not_ptsQt`: `h_□𝒟'λ = 0` for `λ` supported in `Δ̃(y')`, `y' ∉ ptsQt`.
-/
module

public import CoreLean.WalkUnitsSec5
public import CoreLean.ModFromHolder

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
/-- **The second inequality of `eq:unit-conversion`, the point of `Ω_i` near the end of the path.** -/
theorem holderNorm_cmp_end2 (T : Lattices.SeqDom) {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    (hX : RegField T X α₁) (hα0 : 0 ≤ α₁) (hα : 32 * T.L * α₁ ≤ 1)
    (hRM : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {i : ℕ} (hi : i ≤ T.k)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (f : Site (SequenceAverages.N0 T) → Mat) {F : ℝ} (hF : ∀ x, ‖f x‖ ≤ F)
    (hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ i →
      IsShortest x x' γ → f x' ≠ 0 →
        (∀ b ∈ γ, U.val b = ((cfgX X).gauge u).val b) ∧ ∃ z, T.ef z ∈ T.Ω i ∧ Blocks.dinf x' z ≤ T.L ^ i) :
    holderNorm T.L i ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 T)).gauge u) β (fun (_ : Unit) => f) ≤
      holderNorm T.L i U β (fun (_ : Unit) => f) + 12 * T.L * α₁ * F := by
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
  have h1 := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := U) (β := β) hL () hne hd hγ
  have h2 := key x x' γ hne hd hγ
  have e : Ad (V.hol γ) (f x') - f x = (Ad (U.hol γ) (f x') - f x) + (Ad (V.hol γ) (f x') - Ad (U.hol γ) (f x')) := by
    abel
  show ‖Ad (V.hol γ) (f x') - f x‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (Ad (V.hol γ) (f x'))]
  calc _ ≤ ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ i) ^ β * holderNorm T.L i U β (fun (_ : Unit) => f) +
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

open Classical in
/-- **The points of `𝐁` whose `Δ̃` meets the sites within the distance `1` of the support of `h_□`.** -/
def ptsQt : Finset (Site (SequenceAverages.N0 S)) :=
  (detB S.toDomSeq).filter fun y' => ∃ x, (Blocks.dinf x y' : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y' ∧
    ∃ x', Blocks.dinf x' x ≤ 1 ∧ hW S hM hR q x' ≠ 0

include hq in
/-- **The sites within `3a_{j(y')}` of a point `y'` of `ptsQt` lie within `3sM` of the centre** (`M ≥ L³`). -/
lemma near_of_ptsQt (hM3 : 3 ≤ S.mM) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {p : Site (SequenceAverages.N0 S)} (hp : (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y') :
    dist (S.ef p) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
  classical
  obtain ⟨-, x2, hx2y, x', hx'x2, hh⟩ := Finset.mem_filter.1 hy'
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hL3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have h1 := dist_lt_of_hW_ne hM hR (q := q) hh
  have hd2 : ‖S.ef x2 - S.ef x'‖ ≤ eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    have : (Blocks.dinf x' x2 : ℝ) ≤ 1 := by exact_mod_cast hx'x2
    nlinarith
  have h2 : dist (S.ef x2) (cubeC hM hR (q := q)) ≤ eta S.L S.k + 2 / 3 * sM S q.1 :=
    LocalSpec.dist_le_of_close hd2 h1.le
  have hsMpos := sM_pos (S := S) q.1
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hsc := sc_le_of_near hM hR hq (x := x2) (by linarith)
  -- the scale of `y'`
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR' : 12 * (S.L : ℝ) ≤ S.R := by exact_mod_cast hR
    push_cast
    have h4 : 12 * (S.L : ℝ) * (S.L : ℝ) ^ 3 ≤ (S.R : ℝ) * (S.L : ℝ) ^ S.mM :=
      mul_le_mul hR' hL3 (by positivity) (by positivity)
    nlinarith
  have hns := near_scale_two S hRM8 (y' := y') (z := x2) (by linarith)
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hpx2 : (Blocks.dinf p x2 : ℝ) ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq).sc y' := by
    have t := Blocks.dinf_triangle p y' x2
    have t' : (Blocks.dinf p x2 : ℝ) ≤ Blocks.dinf p y' + Blocks.dinf y' x2 := by exact_mod_cast t
    rw [Blocks.dinf_comm y' x2] at t'
    linarith
  have hd3 : ‖S.ef p - S.ef x2‖ ≤ 4 * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    exact mul_le_mul_of_nonneg_right (by linarith) heta.le
  have h3 := LocalSpec.dist_le_of_close hd3 h2
  have hL2 : 3 * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k ≤ sM S q.1 := by
    rw [hsM]
    have h33 : 3 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := by
      have : (S.L : ℝ) ^ 3 = S.L * (S.L : ℝ) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hL (by positivity)
    have : 3 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := h33.trans hL3
    have hq0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hq0]
  nlinarith

include hq in
/-- **A point of `ptsQt` is a point of the local sequence of the same scale.** -/
lemma ptsQt_T (hM3 : 3 ≤ S.mM) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q)) :
    y' ∈ detB (cubeT hM hR hq hme heM).toDomSeq ∧
      (cubeT hM hR hq hme heM).toDomSeq.sc y' = S.toDomSeq.sc y' := by
  classical
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  obtain ⟨x0, -, hx0⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy').1
  have hscP : ∀ p, (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' →
      (D.toSeqDom).toDomSeq.sc p = S.toDomSeq.sc p := fun p hp =>
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc p
      ((near_of_ptsQt hM hR hq hM3 hy' hp).trans (by push_cast; linarith)) n
  have hx0y : (Blocks.dinf x0 y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' := by
    have hm := mem_blk_bc S x0
    rw [hx0] at hm
    have := dinf_lt_of_blk S hm
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by positivity
    linarith
  have hsc0 := hscP x0 hx0y
  have hbc : bc (D.toSeqDom).toDomSeq x0 = y' := by
    have : bc (D.toSeqDom).toDomSeq x0 = bc S.toDomSeq x0 := by unfold bc; rw [hsc0]; rfl
    rw [this, hx0]
  refine ⟨hbc ▸ Finset.mem_image.2 ⟨x0, Finset.mem_univ _, rfl⟩, ?_⟩
  have h1 : (D.toSeqDom).toDomSeq.sc y' = (D.toSeqDom).toDomSeq.sc x0 := by
    have := sc_bc (D.toSeqDom).toDomSeq x0
    rwa [hbc] at this
  have h2 : S.toDomSeq.sc y' = S.toDomSeq.sc x0 := by rw [← hx0, sc_bc]
  exact h1.trans (hsc0.trans h2.symm)

include hq in
/-- **The sites within `3a_{j(y')}` of a point `y'` of `ptsQt` lie in the Dirichlet domain of the cube.** -/
lemma ptsQt_cubeD (hM3 : 3 ≤ S.mM) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {p : Site (SequenceAverages.N0 S)} (hp : (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y') :
    p ∈ cubeD (S := S) hM hR hq hme heM := by
  have h1 := near_of_ptsQt hM hR hq hM3 hy' hp
  show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  have hs := sM_pos (S := S) q.1
  push_cast at h0 ⊢
  linarith

/-- **`h_□𝒟'λ = 0`** for `λ` supported in `Δ̃(y')`, `y' ∈ 𝐁 \ ptsQt`. -/
lemma hmulD_zero_of_not_ptsQt [NeZero N] (U : Config N (SequenceAverages.N0 S)) {y' : Site (SequenceAverages.N0 S)}
    (hyB : y' ∈ detB S.toDomSeq) (hy' : y' ∉ ptsQt hM hR (q := q)) {lam : Site (SequenceAverages.N0 S) → Mat}
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0) (b' : Bool) (ν : Fin 4) :
    hmul (hW S hM hR q) (Dd b' U ν lam) = 0 := by
  classical
  have hAd0 : ∀ (W' : GLN), Ad W' (0 : Mat) = 0 := fun W' => by simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  funext z
  simp only [hmul, Pi.zero_apply]
  by_cases hz : hW S hM hR q z = 0
  · rw [hz]; simp
  have hl : ∀ p, Blocks.dinf z p ≤ 1 → lam p = 0 := fun p hp => by
    by_contra hne
    apply hy'
    refine Finset.mem_filter.2 ⟨hyB, p, ?_, z, hp, hz⟩
    by_contra hc
    push_neg at hc
    exact hne (hsupp p hc)
  have h0 : lam z = 0 := hl z (by rw [dinf_self'' S z]; omega)
  have h1 : lam (z + sh b' ν) = 0 := hl _ (by rw [Blocks.dinf_comm]; exact dinf_sh_le b' ν z)
  cases b'
  · have e : z + sh (n := SequenceAverages.N0 S) false ν = z - unit _ ν := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e] at h1
    rw [Dd_false]
    simp only [Dbw, h0, h1, hAd0, sub_zero, smul_zero]
  · have e : z + sh (n := SequenceAverages.N0 S) true ν = z + unit _ ν := by simp only [sh]; simp
    rw [e] at h1
    rw [Dd_true]
    simp only [Dfw, h0, h1, hAd0, sub_zero, smul_zero]

end WalkLocal
end CoreLean

end
