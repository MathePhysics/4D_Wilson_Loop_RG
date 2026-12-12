import CoreLean.VW3e3

/-! # `lem:vertex-walks`, terms (e): the families `ℒ^{μ,A}_□`, `ℒ^{0,A}_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (l. 10183, 10195–10199): each term "has its output in
the support of `h_□`, reads its input there and at the neighbouring sites, and is a polynomial in the values of `𝐔`, of
its transports, and of `K`, `ψ`, `p` there, so that (W2) holds; `lem:one-cube` then makes each collection a family".
* geometry: `far_ball_zero` (blocks outside `□̃⁴`: `h_□` vanishes within `4` of their sites), `near_or_far` (each site
  has its `6`-neighbourhood in `□̃⁹` or `h_□` vanishes within `4` of it), `agree_of_eqOn`;
* `hhA_add`, `hhA_smul`, `LmuAL`, `L0AL`, the (W2) facts and the families `LmuA_family`, `L0A_family`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

omit [NeZero N] in
include hD in
/-- **Far from the cube**: for a block `Δ(y)`, `y ∉ □̃⁴`, `h_□` vanishes within `|·|_∞ ≤ 4` of its sites. -/
lemma far_ball_zero {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : Bp S) (hy : y.1 ∉ enl q 4)
    {x : Fine} (hx : x ∈ (blockOf y : Set Fine)) {w : Fine} (hw : Blocks.dinf w x ≤ 4) :
    hWDir S hM hR hD q w = 0 := by
  have hx' : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := hx
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have h12 := a0_le_sM (S := S) q.1 hM
  have hfar : sM S q.1 ≤ dist (S.ef x) (cubeC hM hR (q := q)) := by
    by_contra hlt
    push_neg at hlt
    have hscx := sc_le_of_near hD hq hlt
    have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by rw [← SFBounds.sc_of_mem_blk S y.2 hx']; exact hscx
    have hd := SFBounds.dinf_lt_of_blk S hx'
    have hxy : dist (S.ef x) (S.ef y.1) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      show ‖emb S.L S.k S.mT x - emb S.L S.k S.mT y.1‖ < _
      rw [norm_emb_sub S.Lpos (N0_eq S)]
      exact mul_lt_mul_of_pos_right hd (eta_pos S.Lpos)
    have hmM : S.mM ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hM; omega
    have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
    have hp : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
    have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
    have hblk : (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ sM S q.1 := by
      rw [hsp]
      calc (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) *
            SequenceAverages.a0 S := mul_le_mul_of_nonneg_right hp ha0.le
        _ = (S.L : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := by ring
        _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) :=
          mul_le_mul_of_nonneg_right hML (by positivity)
    have hyf : (((4 : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef y.1) (cubeC hM hR (q := q)) := by
      by_contra h; push_neg at h; exact hy h
    have htri := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
    rw [dist_comm (S.ef y.1) (S.ef x)] at htri
    push_cast at hyf
    linarith
  by_contra h0
  have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hd : dist (S.ef w) (S.ef x) = (Blocks.dinf w x : ℝ) * eta S.L S.k := dist_ef_le_dinf w x
  have he : eta S.L S.k = SequenceAverages.a0 S := rfl
  have hw' : (Blocks.dinf w x : ℝ) ≤ 4 := by exact_mod_cast hw
  have h2 : dist (S.ef w) (S.ef x) ≤ 4 * SequenceAverages.a0 S := by rw [hd, he]; nlinarith
  have h3 := dist_triangle (S.ef x) (S.ef w) (cubeC hM hR (q := q))
  rw [dist_comm] at h2
  linarith

omit [NeZero N] in
include hD in
/-- **Near or far**: either the sites within `6` of `x` lie in `□̃⁹`, or `h_□` vanishes within `4` of `x`. -/
lemma near_or_far (q : Cube S hM hR) (x : Fine) :
    (∀ w, Blocks.dinf w x ≤ 6 → w ∈ enl q 9) ∨ (∀ w, Blocks.dinf w x ≤ 4 → hWDir S hM hR hD q w = 0) := by
  by_cases h : ∃ w₀, Blocks.dinf w₀ x ≤ 4 ∧ hWDir S hM hR hD q w₀ ≠ 0
  · left
    obtain ⟨w₀, hw₀, h0⟩ := h
    intro w hw
    have hs := sM_pos (S := S) q.1
    have ha0 := SequenceAverages.a0_pos S
    have h12 := a0_le_sM (S := S) q.1 hM
    have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have hww : Blocks.dinf w w₀ ≤ 10 := by
      have := Blocks.dinf_triangle w x w₀
      rw [Blocks.dinf_comm x w₀] at this
      omega
    have hd : dist (S.ef w) (S.ef w₀) = (Blocks.dinf w w₀ : ℝ) * eta S.L S.k := dist_ef_le_dinf w w₀
    have he : eta S.L S.k = SequenceAverages.a0 S := rfl
    have hww' : (Blocks.dinf w w₀ : ℝ) ≤ 10 := by exact_mod_cast hww
    have h2 : dist (S.ef w) (S.ef w₀) ≤ 10 * SequenceAverages.a0 S := by rw [hd, he]; nlinarith
    have h3 := dist_triangle (S.ef w) (S.ef w₀) (cubeC hM hR (q := q))
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  · right
    push_neg at h
    exact h

omit [NeZero N] in
/-- **Agreement near a site** from `Φ.EqOn Φ' □̃⁹` when the `6`-neighbourhood of `x` lies in `□̃⁹`. -/
lemma agree_of_eqOn {q : Cube S hM hR} {Φ Φ' : Quad S N} (hE : Φ.EqOn Φ' (enl q 9)) {x : Fine}
    (hx : ∀ w, Blocks.dinf w x ≤ 6 → w ∈ enl q 9) :
    (∀ μ z, Blocks.dinf z x ≤ 4 → Φ.U μ z = Φ'.U μ z) ∧ (∀ μ ν z, Blocks.dinf z x ≤ 4 → Φ.K μ ν z = Φ'.K μ ν z) ∧
    (∀ z, Blocks.dinf z x ≤ 4 → Φ.ψ z = Φ'.ψ z) ∧ (∀ μ z, Blocks.dinf z x ≤ 4 → Φ.p μ z = Φ'.p μ z) := by
  refine ⟨fun μ z hz => (hE.2.1 μ z (hx z (by omega)) (hx _ ?_)).1, fun μ ν z hz => hE.2.2 μ ν z (hx z (by omega))
    (hx _ ?_) (hx _ ?_) (hx _ ?_), fun z hz => hE.1 z (hx z (by omega)), fun μ z hz =>
    (hE.2.1 μ z (hx z (by omega)) (hx _ ?_)).2⟩
  · have := dinf_add_succ (μ := μ) hz; omega
  · have := dinf_add_succ (μ := μ) hz; omega
  · have := dinf_add_succ (μ := ν) hz; omega
  · have := dinf_add_succ (μ := ν) (dinf_add_succ (μ := μ) hz); omega
  · have := dinf_add_succ (μ := μ) hz; omega

omit [NeZero N] in
lemma hhA_add (q : Cube S hM hR) (A A' : Form1 N (SequenceAverages.N0 S)) :
    hhA hD q (A + A') = hhA hD q A + hhA hD q A' := by
  funext ν z; simp only [hhA, Pi.add_apply, map_add]

omit [NeZero N] in
lemma hhA_smul (q : Cube S hM hR) (c : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
    hhA hD q (c • A) = c • hhA hD q A := by
  funext ν z; simp only [hhA, Pi.smul_apply, map_smul]

/-- `ℒ^{μ,A}_□` as a linear map. -/
def LmuAL (q : Cube S hM hR) (Φ : Quad S N) (μ : Fin 4) : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (Fine → Mat) where
  toFun A := LmuA hD q Φ A μ
  map_add' A A' := by
    funext x
    have h := kV_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p (hhA hD q A) (hhA hD q A') 0 0 μ x
    rw [add_zero] at h
    simp only [LmuA, Pi.add_apply, Pi.smul_apply, hhA_add, h, smul_add]
  map_smul' c A := by
    funext x
    have h := kV_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p c (hhA hD q A) 0 μ x
    rw [smul_zero] at h
    simp only [LmuA, Pi.smul_apply, hhA_smul, h, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

/-- `ℒ^{0,A}_□` as a linear map. -/
def L0AL (q : Cube S hM hR) (Φ : Quad S N) : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] (Fine → Mat) where
  toFun A := L0A hD q Φ A
  map_add' A A' := by
    funext x
    have h := k0V_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p (hhA hD q A) (hhA hD q A') 0 0 x
    rw [add_zero] at h
    simp only [L0A, Pi.add_apply, Pi.smul_apply, hhA_add, h, smul_add]
  map_smul' c A := by
    funext x
    have h := k0V_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p c (hhA hD q A) 0 x
    rw [smul_zero] at h
    simp only [L0A, Pi.smul_apply, hhA_smul, h, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

omit [NeZero N] in
/-- `k_μ` and `k₀` vanish at `x` when `A₂` vanishes within `4` of `x` and `λ₂ = 0`. -/
lemma kV_k0V_zero_near (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (x : Fine) (hA : ∀ μ z, Blocks.dinf z x ≤ 4 → A μ z = 0) :
    (∀ μ, kV a U A 0 K ψ p μ x = 0) ∧ k0V a U A 0 K ψ p x = 0 := by
  have h00 : ∀ μ, kV a U A 0 K ψ p μ x = kV a U 0 0 K ψ p μ x := fun μ =>
    kV_congr a (fun _ _ _ => rfl) hA (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) μ
  have h01 : k0V a U A 0 K ψ p x = k0V a U 0 0 K ψ p x :=
    k0V_congr a (fun _ _ _ => rfl) hA (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have z1 : (0 : Form1 N (SequenceAverages.N0 S)) = (0 : ℂ) • (0 : Form1 N (SequenceAverages.N0 S)) := by simp
  have z0 : (0 : Form0 N (SequenceAverages.N0 S)) = (0 : ℂ) • (0 : Form0 N (SequenceAverages.N0 S)) := by simp
  refine ⟨fun μ => ?_, ?_⟩
  · rw [h00, z1, z0, kV_smul, zero_smul]
  · rw [h01, z1, z0, k0V_smul, zero_smul]

omit [NeZero N] in
open Classical in
lemma hhA_reads (q : Cube S hM hR) (β : ℝ) (f : Form1 N (SequenceAverages.N0 S)) :
    hhA hD q f = hhA hD q ((fieldKind1 (N := N) (S := S) β).rest (enl q 4) f) := by
  funext ν z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f ν z) =
    ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • (if z ∈ enl q 4 then f ν z else 0))
  split_ifs with hz
  · rfl
  · simp [hWDir_zero_of_not_mem hD hz]

omit [NeZero N] in
lemma hhA_gauge (q : Cube S hM hR) (β : ℝ) (u : Fine → GLN) (f : Form1 N (SequenceAverages.N0 S)) :
    hhA hD q ((fieldKind1 (N := N) (S := S) β).act u f) = AdF1 u (hhA hD q f) := by
  funext ν z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • Ad (u z) (f ν z)) =
    Ad (u z) (((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f ν z))
  rw [Ad_smul, Ad_smul]

omit [NeZero N] in
/-- An evaluation of a component of `v` is analytic. -/
lemma an_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {g : E → ι₁ → ι₂ → Mat} {v : E} (h : AnalyticAt ℂ g v) (i : ι₁) (j : ι₂) : AnalyticAt ℂ (fun z => g z i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

omit [NeZero N] in
/-- **The moved links are analytic** in the move. -/
lemma move_links_analytic (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun z => ((Quad.move U z).U i x : Mat)) v := by
  have hlin : AnalyticAt ℂ (fun z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • z.1) i x)) v := by
    have hf : AnalyticAt ℂ (fun z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => z.1) v :=
      (ContinuousLinearMap.fst ℂ _ _).analyticAt v
    have h0 := an_comp hf i x
    exact ((h0.const_smul (c := ((SequenceAverages.a0 S : ℝ) : ℂ))).const_smul (c := Complex.I))
  have e : ∀ z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      ((Quad.move U z).U i x : Mat) =
        NormedSpace.exp (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • z.1) i x)) * ((U i x : GLN) : Mat) :=
    fun z => by
      show ((expU (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • z.1) i x)) * U i x : GLN) : Mat) = _
      rw [Units.val_mul, expU_val]
  simp only [e]
  exact ((NormedSpace.exp_analytic _).comp hlin).mul analyticAt_const

omit [NeZero N] in
lemma an_comp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] {g : E → ι₁ → ι₂ → ι₃ → Mat} {v : E} (h : AnalyticAt ℂ g v) (i : ι₁) (j : ι₂) (k : ι₃) :
    AnalyticAt ℂ (fun z => g z i j k) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j) k

omit [NeZero N] in
/-- The second entry of a move is analytic in the move. -/
lemma move_data_analytic
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    (∀ i j x, AnalyticAt ℂ (fun z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => z.2.1 i j x) v) ∧
    (∀ x, AnalyticAt ℂ (fun z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => z.2.2.1 x) v) ∧
    (∀ i x, AnalyticAt ℂ (fun z : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => z.2.2.2 i x) v) := by
  have hK := ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S)) _)).analyticAt v
  have hψ := ((ContinuousLinearMap.fst ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S)) _))).analyticAt v
  have hp := ((ContinuousLinearMap.snd ℂ _ _).comp ((ContinuousLinearMap.snd ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S)) _))).analyticAt v
  exact ⟨fun i j x => an_comp3 hK i j x, fun x => analyticAt_pi_iff.1 hψ x, fun i x => an_comp hp i x⟩

omit [NeZero N] in
lemma AdF0_zero (u : Fine → GLN) : AdF0 u (0 : Form0 N (SequenceAverages.N0 S)) = 0 := by
  funext z; simp [AdF0, Ad]

include hD in
/-- **The family `ℒ^{μ,A}_□`** on `𝔔^γ_v`, from fields (`1`-forms) to sources, `p = −1`. -/
theorem LmuA_family {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L) (RW : ℕ) (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) (μ : Fin 4) :
    IsWalkFamily G (fieldKind1 β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (CmuA S * γ)) (-1) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (CmuA S * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (LmuAL hD q.1 Φ μ)) := by
  have hb : 0 ≤ CmuA S * γ := by unfold CmuA; positivity
  refine oneCube_family_near (fieldKind1 β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ hb (-1) hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · show LmuA hD q.1 Φ f μ = LmuA hD q.1 Φ ((fieldKind1 β).rest (enl q.1 4) f) μ
    simp only [LmuA]; rw [← hhA_reads hD q.1 β f]
  · refine le_antisymm (supSet_le _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hz := (kV_k0V_zero_near (PairConcrete.aC S) Φ.U (hhA hD q.1 f) Φ.K Φ.ψ Φ.p x fun ν z hz =>
      hh_zero hD q.1 (f ν) (far_ball_zero hD q.2 y hy hx hz)).1 μ
    show ‖fun _ : Unit => LmuA hD q.1 Φ f μ x‖ ≤ 0
    simp [LmuA, hz]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β f y).trans
      (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact LmuA_bound hD hG hc hM3 hRM3 hL4 q.2 hQ.1 hγ hQ.2 f hy hM0
      (fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd)) μ
  · refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show LmuA hD q.1 Φ f μ x = LmuA hD q.1 Φ' f μ x
    simp only [LmuA, Pi.smul_apply]
    rcases near_or_far hD q.1 x with hn | hf
    · obtain ⟨hU, hK, hψ, hp⟩ := agree_of_eqOn hEq hn
      rw [kV_congr _ hU (fun _ _ _ => rfl) (fun _ _ => rfl) hK hψ hp μ]
    · have hA : ∀ ν z, Blocks.dinf z x ≤ 4 → hhA hD q.1 f ν z = 0 := fun ν z hz =>
        hh_zero hD q.1 (f ν) (hf z hz)
      rw [(kV_k0V_zero_near _ Φ.U _ Φ.K Φ.ψ Φ.p x hA).1 μ, (kV_k0V_zero_near _ Φ'.U _ Φ'.K Φ'.ψ Φ'.p x hA).1 μ]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
    have h := (vxa_weak_analytic (PairConcrete.aC S) (V := fun z => (Quad.move U z).U)
      (A := fun _ => hhA hD q.1 f) (l := fun _ => 0) (K := fun z => z.2.1) (ψ := fun z => z.2.2.1)
      (p := fun z => z.2.2.2) (q := v) (move_links_analytic U v) (fun _ _ => analyticAt_const)
      (fun _ => analyticAt_const) hK hψ hp).2
    exact (analyticAt_pi_iff.1 h μ).const_smul (c := (1 / 2 : ℂ))
  · funext x
    have hg := kV_gauge (PairConcrete.aC S) u (U := Φ.U) (A := hhA hD q.1 f) (l := 0) (K := Φ.K) (ψ := Φ.ψ)
      (p := Φ.p) μ x
    rw [AdF0_zero] at hg
    show (1 / 2 : ℂ) • kV (PairConcrete.aC S) (Φ.U.gauge u) (hhA hD q.1 ((fieldKind1 β).act u f)) 0
      (AdF2 u Φ.K) (AdF0 u Φ.ψ) (AdF1 u Φ.p) μ x = Ad (u x) ((1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U
        (hhA hD q.1 f) 0 Φ.K Φ.ψ Φ.p μ x)
    rw [hhA_gauge, hg, Ad_smul]

include hD in
/-- **The family `ℒ^{0,A}_□`** on `𝔔^γ_v`, from fields (`1`-forms) to sources, `p = −2`. -/
theorem L0A_family {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L) (RW : ℕ) (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind1 β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0A S * γ)) (-2) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0A S * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (L0AL hD q.1 Φ)) := by
  have hb : 0 ≤ C0A S * γ := by unfold C0A; have := cpuL_nonneg S; positivity
  refine oneCube_family_near (fieldKind1 β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ hb (-2) hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · show L0A hD q.1 Φ f = L0A hD q.1 Φ ((fieldKind1 β).rest (enl q.1 4) f)
    simp only [L0A]; rw [← hhA_reads hD q.1 β f]
  · refine le_antisymm (supSet_le _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hz := (kV_k0V_zero_near (PairConcrete.aC S) Φ.U (hhA hD q.1 f) Φ.K Φ.ψ Φ.p x fun ν z hz =>
      hh_zero hD q.1 (f ν) (far_ball_zero hD q.2 y hy hx hz)).2
    show ‖fun _ : Unit => L0A hD q.1 Φ f x‖ ≤ 0
    simp [L0A, hz]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β f y).trans
      (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact L0A_bound hD hG hc hM3 hRM3 hL4 q.2 hQ.1 hγ hQ.2 f hy hM0
      (fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd))
  · refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show L0A hD q.1 Φ f x = L0A hD q.1 Φ' f x
    simp only [L0A, Pi.smul_apply]
    rcases near_or_far hD q.1 x with hn | hf
    · obtain ⟨hU, hK, hψ, hp⟩ := agree_of_eqOn hEq hn
      rw [k0V_congr _ hU (fun _ _ _ => rfl) (fun _ _ => rfl) hK hψ hp]
    · have hA : ∀ ν z, Blocks.dinf z x ≤ 4 → hhA hD q.1 f ν z = 0 := fun ν z hz =>
        hh_zero hD q.1 (f ν) (hf z hz)
      rw [(kV_k0V_zero_near _ Φ.U _ Φ.K Φ.ψ Φ.p x hA).2, (kV_k0V_zero_near _ Φ'.U _ Φ'.K Φ'.ψ Φ'.p x hA).2]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
    have h := (vxa_weak_analytic (PairConcrete.aC S) (V := fun z => (Quad.move U z).U)
      (A := fun _ => hhA hD q.1 f) (l := fun _ => 0) (K := fun z => z.2.1) (ψ := fun z => z.2.2.1)
      (p := fun z => z.2.2.2) (q := v) (move_links_analytic U v) (fun _ _ => analyticAt_const)
      (fun _ => analyticAt_const) hK hψ hp).1
    exact h.const_smul (c := (1 / 2 : ℂ))
  · funext x
    have hg := k0V_gauge (PairConcrete.aC S) u (U := Φ.U) (A := hhA hD q.1 f) (l := 0) (K := Φ.K) (ψ := Φ.ψ)
      (p := Φ.p) x
    rw [AdF0_zero] at hg
    show (1 / 2 : ℂ) • k0V (PairConcrete.aC S) (Φ.U.gauge u) (hhA hD q.1 ((fieldKind1 β).act u f)) 0
      (AdF2 u Φ.K) (AdF0 u Φ.ψ) (AdF1 u Φ.p) x = Ad (u x) ((1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U
        (hhA hD q.1 f) 0 Φ.K Φ.ψ Φ.p x)
    rw [hhA_gauge, hg, Ad_smul]

end WalkFamilies
end CoreLean

end
