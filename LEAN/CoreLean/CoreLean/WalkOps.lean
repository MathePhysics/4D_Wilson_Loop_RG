/-
The operators of the walk expansion of `G'` of the fine model as continuous linear maps (BALABAN_CORE.tex, the proof of
`thm:walks`): `Δ = Δ'_𝖺(𝐔)`, the multiplications `h_□`, and the local operators `G'_□` of the cubes `□ ∈ 𝒟`
(`G'` of the local sequence of `□` at `𝐔`, `0` for the indices which are not cubes of `𝒟`).

* `hmulL`, `hC`: the multiplication by a real function;
* `DeltaC`: `Δ'_𝖺(𝐔)`;
* `GC`: the local operators;
* `ptsB`: the points of `ptsQ` as points of `𝐁`;
* `Efac_apply`: the factor `K'(h_□)G'_□h_□` at a site is `commE`.
-/
module

public import CoreLean.WalkInstance

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {n : ℕ} [NeZero n]

/-- The multiplication by a real function as a linear map. -/
def hmulL (h : Site n → ℝ) : Module.End ℂ (Site n → Mat) where
  toFun := hmul h
  map_add' v w := by funext x; simp only [hmul, Pi.add_apply, smul_add]
  map_smul' c v := by funext x; simp only [hmul, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

/-- The multiplication by a real function as a continuous linear map. -/
def hC (h : Site n → ℝ) : (Site n → Mat) →L[ℂ] (Site n → Mat) := LinearMap.toContinuousLinearMap (hmulL h)

lemma hC_apply (h : Site n → ℝ) (v : Site n → Mat) : hC h v = hmul h v := rfl

variable (S : SeqDom)

/-- `Δ'_𝖺(𝐔)` as a continuous linear map. -/
def DeltaC (U : Config N (SequenceAverages.N0 S)) :
    (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  LinearMap.toContinuousLinearMap (DeltaS S.toDomSeq U (Wf S U))

lemma DeltaC_apply (U : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → Mat) :
    DeltaC S U v = DeltaS S.toDomSeq U (Wf S U) v := rfl

variable {S} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The local operators** `G'_□` for the cubes `□ ∈ 𝒟`, `0` for the other indices. -/
def GC (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx) :
    (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then
    LinearMap.toContinuousLinearMap
      (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
  else 0

lemma GC_apply (U : Config N (SequenceAverages.N0 S)) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) (v : Site (SequenceAverages.N0 S) → Mat) :
    GC hM hR hme heM U q v =
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v := by
  classical
  simp only [GC, dif_pos hq]
  rfl

/-- The points of `ptsQ` as points of `𝐁`. -/
def ptsB (q : (WalkBridge.toScales S hM hR).Idx) : Finset (Bp S) :=
  (ptsQ hM hR (q := q)).subtype (· ∈ detB S.toDomSeq)

lemma mem_ptsB {q : (WalkBridge.toScales S hM hR).Idx} {y : Bp S} : y ∈ ptsB hM hR q ↔ y.1 ∈ ptsQ hM hR (q := q) :=
  Finset.mem_subtype

/-- **The factor `K'(h_□)G'_□h_□` at a site** is `commE`. -/
lemma Efac_apply (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) (x : Site (SequenceAverages.N0 S)) :
    Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ x =
      commE S.toDomSeq U (Wf S U) (hW S hM hR q) x (GC hM hR hme heM U q (hmul (hW S hM hR q) μ)) := by
  simp only [Efac, Kp, ContinuousLinearMap.coe_mul, Function.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_sub', Pi.sub_apply, hC_apply, DeltaC_apply, commE, hmul]
  rfl

/-! ### The vanishing of the factors outside `ptsQ` -/

/-- **The factor of a cube vanishes on the blocks outside `ptsQ`.** -/
lemma Efac_vanish (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) :
    nrmB S (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y = 0 := by
  classical
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  rw [Efac_apply]
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hz : ∀ x0 x', bc S.toDomSeq x0 = y.1 → Blocks.dinf x' x0 ≤ 1 → hW S hM hR q x' = 0 := by
    intro x0 x' h0 h1
    by_contra hne
    apply hy
    rw [mem_ptsB]
    unfold ptsQ
    simp only [Finset.mem_filter]
    exact ⟨y.2, x0, h0, x', h1, hne⟩
  have hself : ∀ z : Site (SequenceAverages.N0 S), Blocks.dinf z z ≤ 1 := fun z => by
    rw [dinf_self'' S z]; omega
  have hpm : ∀ ν, hW S hM hR q (x + unit _ ν) = 0 ∧ hW S hM hR q (x - unit _ ν) = 0 := fun ν =>
    ⟨hz x _ hbx (dinf_add_unit x ν), hz x _ hbx (by
      have := dinf_add_unit (x - unit _ ν) ν
      rwa [sub_add_cancel, Blocks.dinf_comm] at this)⟩
  have hblk : ∀ o ∈ DiscretePoincare.box 4 (S.toDomSeq.L ^ S.toDomSeq.sc (bc S.toDomSeq x)),
      hW S hM hR q (phi S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x) o) = 0 := by
    intro o ho
    have hφ : phi S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x) o ∈
        Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x) := by
      obtain ⟨hlat, hjk, -⟩ := detB_facts S (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
      exact phi_mem (S := S.toDomSeq) _ hjk hlat ho
    have hb := bc_of_mem_blk S.toDomSeq (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩) hφ
    exact hz _ _ (hb.trans hbx) (hself _)
  rw [commE_vanish S.toDomSeq U (Wf S U) (hW S hM hR q) x _ (hz x x hbx (hself x)) hpm hblk, norm_zero]

/-! ### The factor bound on `ptsB` -/

lemma InD_of_ptsQ {q : (WalkBridge.toScales S hM hR).Idx} {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ ptsQ hM hR (q := q)) : (WalkBridge.toDomains S hM hR).InD q := by
  classical
  obtain ⟨-, -, -, x', -, hne⟩ := Finset.mem_filter.1 hy
  by_contra hq
  apply hne
  simp only [hW, Domains.hpu, if_neg hq]

/-- **The sum over `ptsQ` as a sum over `ptsB`.** -/
lemma sum_ptsQ_eq (q : (WalkBridge.toScales S hM hR).Idx) (f : Site (SequenceAverages.N0 S) → ℝ) :
    ∑ z ∈ ptsQ hM hR (q := q), f z = ∑ z ∈ ptsB hM hR q, f z.1 := by
  classical
  symm
  exact Finset.sum_subtype_of_mem f fun z hz => (Finset.mem_filter.1 hz).1
/-- **`FBound` clause 2 for the factors `K'(h_□)G'_□h_□`**: on the blocks of `ptsB`, with the constant `C_w/L^{m_M}`, the
rate `(7/8)δ`, and the distance `d_F`, given the data of `cube_fine_ops` (`r = 0`). -/
theorem Efac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q) :
    nrmB S (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y ≤
      (8 * (776 * max C1 3 * S.L + 3) * S.L * Real.sqrt N * (2 * (cubeT hM hR hq hme heM).L *
          Real.exp (7 / 8 * δ * ((cubeT hM hR hq hme heM).L + 4)) *
          Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁) +
        4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 * Real.sqrt N *
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) +
        16 * (776 * max C1 3 * S.L + 3) * S.L * N * Real.sqrt N *
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4)) /
        (S.L : ℝ) ^ S.mM * ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
  set ν : Site (SequenceAverages.N0 S) → ℝ := fun z => if hz : z ∈ detB S.toDomSeq then nrmB S μ ⟨z, hz⟩ else 0
    with hνdef
  have hν0 : ∀ z, 0 ≤ ν z := fun z => by simp only [hνdef]; split_ifs; exacts [nrmB_nonneg _ _, le_rfl]
  have hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → ‖μ x'‖ ≤ ν z := by
    intro z hz x' hx'
    have hzD : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
    simp only [hνdef, dif_pos hzD]
    have := mem_blk_bc S x'
    rw [hx'] at this
    exact norm_le_nrmB μ ⟨z, hzD⟩ this
  have hsum0 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hCv := hcn.1
  have hCg := hcn.2
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hKw : 0 ≤ (8 * (776 * max C1 3 * S.L + 3) * S.L * Real.sqrt N * (2 * (cubeT hM hR hq hme heM).L *
          Real.exp (7 / 8 * δ * ((cubeT hM hR hq hme heM).L + 4)) *
          Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁) +
        4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 * Real.sqrt N *
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) +
        16 * (776 * max C1 3 * S.L + 3) * S.L * N * Real.sqrt N *
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4)) /
        (S.L : ℝ) ^ S.mM := by
    have : (0 : ℝ) < (cubeT hM hR hq hme heM).L := hL0
    positivity
  refine nrmB_le_of (mul_nonneg hKw hsum0) fun x hx => ?_
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  rw [Efac_apply, GC_apply hM hR hme heM U hq]
  refine (factor_S hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 hyQ hbx μ ν hν0 hν).trans ?_
  rw [sum_ptsQ_eq, ← Finset.mul_sum]
  have hjy : (S.toDomSeq).sc y.1 ≤ (q.1 : ℕ) + 1 := by
    have hn := near_of_ptsQ hM hR hq hM3 hyQ hbx
    have hs := sM_pos (S := S) q.1
    have h1 := sc_le_of_near hM hR hq (x := x) (by linarith)
    rw [← hbx, sc_bc]; exact h1
  have hKle := Kfac_le hM hR (q := q) (cubeT hM hR hq hme heM) N δ α₁ rfl hδ.le hCv hCg hC10 hC20 hjy
  have hsumν : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * ν z.1 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hν0 _)
  refine (mul_le_mul_of_nonneg_right hKle hsumν).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [hνdef, dif_pos z.2]

theorem Ffac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q) :
    nrmB S (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y ≤
      (Real.sqrt N * (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1))) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set h := hW S hM hR q
  have hWc := isWalkCube_of_InD hM hR hq
  have heta := eta_pos (k := S.k) S.Lpos
  set ν : Site (SequenceAverages.N0 S) → ℝ := fun z => if hz : z ∈ detB S.toDomSeq then nrmB S μ ⟨z, hz⟩ else 0
    with hνdef
  have hν0 : ∀ z, 0 ≤ ν z := fun z => by simp only [hνdef]; split_ifs; exacts [nrmB_nonneg _ _, le_rfl]
  have hsum0 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hK0 : 0 ≤ Real.sqrt N * (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hcn.1 (by positivity))
  refine nrmB_le_of (mul_nonneg hK0 hsum0) fun x hx => ?_
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hnear := near_of_ptsQ hM hR hq hM3 hyQ hbx
  have hsM := sM_pos (S := S) q.1
  have hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x
      (hnear.trans (by push_cast; linarith)) n
  -- the value at `x` in the frame of the local sequence
  have hval : Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ x =
      ((h x : ℝ) : ℂ) • Ad (u x) (Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)) (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM)
        (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹) (hmul h μ)) x) := by
    have e3 : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) (hmul h μ) =
        SFCov.AdL0 (cubeT hM hR hq hme heM) u (Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)) (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹) (hmul h μ))) := by
      rw [hGp]; rfl
    change hmul h (GC hM hR hme heM U q (hmul h μ)) x = _
    rw [GC_apply hM hR hme heM U hq]
    exact congrArg (fun w => ((h x : ℝ) : ℂ) • w x) e3
  rw [hval, norm_smul, Complex.norm_real, Real.norm_eq_abs, SupportCont.opNorm_Ad_unitary (hu x)]
  have hmem := hW_mem S hM hR q x
  refine (mul_le_of_le_one_left (norm_nonneg _) (by rw [abs_of_nonneg hmem.1]; exact hmem.2)).trans ?_
  have hbcT : bc (D.toSeqDom).toDomSeq x = y.1 := by
    have : bc (D.toSeqDom).toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hsc]; rfl
    exact this.trans hbx
  have hyT : y.1 ∈ detB (D.toSeqDom).toDomSeq := hbcT ▸ Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have hxT : x ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y.1) y.1 := by
    have := mem_blk_bc D.toSeqDom x
    rwa [hbcT] at this
  have hscy : (D.toSeqDom).toDomSeq.sc y.1 = S.toDomSeq.sc y.1 := by
    have h1 : (D.toSeqDom).toDomSeq.sc y.1 = (D.toSeqDom).toDomSeq.sc x := by
      have := sc_bc (D.toSeqDom).toDomSeq x
      rwa [hbcT] at this
    have h2 : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := by rw [← hbx, sc_bc]
    exact h1.trans (hsc.trans h2.symm)
  set lam := SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ) with hlam
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hΛ : ∀ z, 0 ≤ Λ z := fun z => by simp only [hΛdef]; split_ifs; exacts [hν0 z, le_rfl]
  have hbd : ∀ z : Site (SequenceAverages.N0 S), z ∈ detB (D.toSeqDom).toDomSeq →
      ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc z) z, hs (lam x') ≤ Λ z := by
    intro z hz x' hx'
    by_cases h0 : h x' = 0
    · have : lam x' = 0 := by
        simp only [hlam, SFCov.AdL0_apply, hmul, h0, Complex.ofReal_zero, zero_smul]
        simp [Ad]
      rw [this]
      simpa [hs, hs2, ntr] using hΛ z
    · have hnx' := dist_lt_of_hW_ne hM hR (q := q) h0
      have hsc' : (D.toSeqDom).toDomSeq.sc x' = S.toDomSeq.sc x' :=
        sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x'
          (hnx'.le.trans (by push_cast; linarith)) n
      have hbz : bc (D.toSeqDom).toDomSeq x' = z := bc_of_mem_blk _ hz hx'
      have hbS : bc S.toDomSeq x' = z := by
        have : bc (D.toSeqDom).toDomSeq x' = bc S.toDomSeq x' := by unfold bc; rw [hsc']; rfl
        exact this.symm.trans hbz
      have hzD : z ∈ detB S.toDomSeq := hbS ▸ Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩
      have hzP : z ∈ ptsQ hM hR (q := q) := by
        unfold ptsQ
        simp only [Finset.mem_filter]
        exact ⟨hzD, x', hbS, x', by rw [dinf_self'' S x']; omega, h0⟩
      have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      have hmem' := hW_mem S hM hR q x'
      have hx'B : x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc (⟨z, hzD⟩ : Bp S).1) (⟨z, hzD⟩ : Bp S).1 := by
        have := mem_blk_bc S x'
        rwa [hbS] at this
      calc hs (lam x') = hs (((h x' : ℝ) : ℂ) • μ x') := by
            simp only [hlam, SFCov.AdL0_apply, hmul]
            have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (((h x' : ℝ) : ℂ) • μ x'))
            rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
            exact e.symm
        _ = |h x'| * hs (μ x') := by rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * hs (μ x') :=
            mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hmem'.1]; exact hmem'.2) (hs_nonneg _)
        _ = hs (μ x') := one_mul _
        _ ≤ ‖μ x'‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
        _ ≤ ν z := by simp only [hνdef, dif_pos hzD]; exact norm_le_nrmB μ ⟨z, hzD⟩ hx'B
  have hF := values_frame H hyT hxT lam Λ hΛ hbd
  refine hF.trans ?_
  have hK' : 0 ≤ Real.sqrt N * (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
      (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) * ((cubeT hM hR hq hme heM).L : ℝ) ^
        (2 * (D.toSeqDom).toDomSeq.sc y.1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hcn.1 (by have : (0 : ℝ) < (cubeT hM hR hq hme heM).L := hL0; positivity))
  refine (sum_conv _ _ _ hK' (fun z => Real.exp (-(7 / 8 * δ * (cubeT hM hR hq hme heM).dF y.1 z)))
    (fun z => Real.exp (-(7 / 8 * δ * S.dF y.1 z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_).trans
    (le_of_eq ?_)
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y.1 z
  · refine (sum_ptsQ_eq hM hR q (fun z : Site (SequenceAverages.N0 S) => Real.sqrt N *
        (Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N) (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
          ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (D.toSeqDom).toDomSeq.sc y.1)) *
        (Real.exp (-(7 / 8 * δ * S.dF y.1 z)) * ν z))).trans ?_
    rw [← Finset.mul_sum]
    have hc : ((cubeT hM hR hq hme heM).L : ℝ) ^ (2 * (D.toSeqDom).toDomSeq.sc y.1) =
        (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := by rw [hscy]
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hνdef, dif_pos z.2]

/-- **The factor `h_□G'_□h_□` vanishes on the blocks outside `ptsQ`.** -/
lemma Ffac_vanish (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) :
    nrmB S (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ) y = 0 := by
  classical
  refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have h0 : hW S hM hR q x = 0 := by
    by_contra hne
    apply hy
    rw [mem_ptsB]
    unfold ptsQ
    simp only [Finset.mem_filter]
    exact ⟨y.2, x, hbx, x, by rw [dinf_self'' S x]; omega, hne⟩
  change ‖hmul (hW S hM hR q) (GC hM hR hme heM U q (hmul (hW S hM hR q) μ)) x‖ ≤ 0
  simp [hmul, h0]

/-- The scalar term vanishes on output blocks outside its first cube. -/
theorem walkTerm_zero_outside_first (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) :
    nrmB S (walkTerm (DeltaC S U) (fun c => hC (hW S hM hR c))
      (GC hM hR hme heM U) q l μ) y = 0 := by
  rw [walkTerm_apply]
  exact Ffac_vanish hM hR hme heM U q _ hy

/-- The scalar term annihilates a source supported on a block outside its last cube. -/
theorem walkTerm_zero_outside_last (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S}
    (hy : y ∉ ptsB hM hR (lastCube q l)) (hμ : ∀ x, bc S.toDomSeq x ≠ y.val → μ x = 0) :
    walkTerm (DeltaC S U) (fun c => hC (hW S hM hR c)) (GC hM hR hme heM U) q l μ = 0 := by
  let H := fun c => hC (N := N) (hW S hM hR c)
  let A := GC hM hR hme heM U
  have hlast : H (lastCube q l) μ = 0 := by
    funext x
    change hmul (hW S hM hR (lastCube q l)) μ x = 0
    by_cases hxy : bc S.toDomSeq x = y.val
    · have hz : hW S hM hR (lastCube q l) x = 0 := by
        by_contra hn
        apply hy
        rw [mem_ptsB]
        unfold ptsQ
        simp only [Finset.mem_filter]
        exact ⟨y.property, x, hxy, x, by rw [dinf_self'' S x]; omega, hn⟩
      simp [hmul, hz]
    · simp [hmul, hμ x hxy]
  have hcut (s : List (WalkBridge.toScales S hM hR).Idx) (c : (WalkBridge.toScales S hM hR).Idx)
      (hs : H (lastCube c s) μ = 0) : H c (applyE (Efac (DeltaC S U) H A) s μ) = 0 := by
    induction s generalizing c with
    | nil => exact hs
    | cons c' s ih =>
      have htail := ih c' hs
      have he : Efac (DeltaC S U) H A c' (applyE (Efac (DeltaC S U) H A) s μ) = 0 := by
        change ((Kp (DeltaC S U) (H c') * A c') * H c') (applyE (Efac (DeltaC S U) H A) s μ) = 0
        rw [mul_apply_eq_comp, htail, map_zero]
      rw [applyE, he, map_zero]
  change walkTerm (DeltaC S U) H A q l μ = 0
  rw [walkTerm_apply]
  change ((H q * A q) * H q) (applyE (Efac (DeltaC S U) H A) l μ) = 0
  rw [mul_apply_eq_comp, hcut l q hlast, map_zero]

end WalkLocal
end CoreLean

end
