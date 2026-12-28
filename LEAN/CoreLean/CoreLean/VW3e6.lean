module

public import CoreLean.WalkTA6f
public import CoreLean.VW3e5

@[expose] public section

/-! # `lem:vertex-walks`, terms (a), (c), (d): the families `𝒞_□`, `𝓜_□`, `𝒩_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (l. 10184–10194):
`𝒞_□u = (0, h_□²u, 0)` with `p = 0`, `𝓜_□λ = (i[K, h_□²λ], i[ψ, h_□²λ], ½m̃)` with `p = −2`, and
`𝒩_□λ = (0, c[ψ, h_□²λ], 0)` (in the proof `c = −i/2`) with `p = −2`, from fields (`0`-forms) to sources in
divergence form. The bounds are `C_bound`, `M_bound`, `N_bound`, at a configuration with a frame `V` on `□̃⁵`; the frame
is an input `hFr` of the families here, supplied at the quadruples of `𝔔^γ_v(□)` by `frame_walk_data`. (W2): the
output at `x` reads `h_□²λ` within `|·|_∞ ≤ 4` of `x` and the data within `|·|_∞ ≤ 5` (through `𝐉`), so it vanishes
off `□̃⁴`, is local on `□̃⁹`, analytic along moves (`vxa_mTilde`), and covariant (`mTilde_gauge`, `J_gauge`).
* `near_or_far8`, `agree5`, `J_agree`, `J_gauge`, `J_move_analytic`, `divKind_vanish3`, `mTilde_zero_near`;
* `CopL`, `NopL`, `MopL`, `C_family`, `N_family`, `M_family`. -/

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
local notation "Dv" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-! ### Geometry and the locality of `𝐉` -/

omit [NeZero N] in
include hD in
/-- **Near or far**, radius `8`: either the sites within `8` of `x` lie in `□̃⁹`, or `h_□` vanishes within `4` of
`x`. -/
lemma near_or_far8 (q : Cube S hM hR) (x : Fine) :
    (∀ w, Blocks.dinf w x ≤ 8 → w ∈ enl q 9) ∨ (∀ w, Blocks.dinf w x ≤ 4 → hWDir S hM hR hD q w = 0) := by
  by_cases h : ∃ w₀, Blocks.dinf w₀ x ≤ 4 ∧ hWDir S hM hR hD q w₀ ≠ 0
  · left
    obtain ⟨w₀, hw₀, h0⟩ := h
    intro w hw
    have hs := sM_pos (S := S) q.1
    have ha0 := SequenceAverages.a0_pos S
    have h12 := a0_le_sM (S := S) q.1 hM
    have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have hww : Blocks.dinf w w₀ ≤ 12 := by
      have := Blocks.dinf_triangle w x w₀
      rw [Blocks.dinf_comm x w₀] at this
      omega
    have hd : dist (S.ef w) (S.ef w₀) = (Blocks.dinf w w₀ : ℝ) * eta S.L S.k := dist_ef_le_dinf w w₀
    have he : eta S.L S.k = SequenceAverages.a0 S := rfl
    have hww' : (Blocks.dinf w w₀ : ℝ) ≤ 12 := by exact_mod_cast hww
    have h2 : dist (S.ef w) (S.ef w₀) ≤ 12 * SequenceAverages.a0 S := by rw [hd, he]; nlinarith
    have h3 := dist_triangle (S.ef w) (S.ef w₀) (cubeC hM hR (q := q))
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  · right
    push_neg at h
    exact h

omit [NeZero N] in
/-- **Agreement within `5` of a site** from `Φ.EqOn Φ' □̃⁹` when the `7`-neighbourhood of `x` lies in `□̃⁹`. -/
lemma agree5 {q : Cube S hM hR} {Φ Φ' : Quad S N} (hE : Φ.EqOn Φ' (enl q 9)) {x : Fine}
    (hx : ∀ w, Blocks.dinf w x ≤ 7 → w ∈ enl q 9) :
    (∀ μ z, Blocks.dinf z x ≤ 5 → Φ.U μ z = Φ'.U μ z) ∧ (∀ μ ν z, Blocks.dinf z x ≤ 5 → Φ.K μ ν z = Φ'.K μ ν z) ∧
    (∀ z, Blocks.dinf z x ≤ 5 → Φ.ψ z = Φ'.ψ z) ∧ (∀ μ z, Blocks.dinf z x ≤ 5 → Φ.p μ z = Φ'.p μ z) := by
  refine ⟨fun μ z hz => (hE.2.1 μ z (hx z (by omega)) (hx _ ?_)).1, fun μ ν z hz => hE.2.2 μ ν z (hx z (by omega))
    (hx _ ?_) (hx _ ?_) (hx _ ?_), fun z hz => hE.1 z (hx z (by omega)), fun μ z hz =>
    (hE.2.1 μ z (hx z (by omega)) (hx _ ?_)).2⟩
  · have := dinf_add_succ (μ := μ) hz; omega
  · have := dinf_add_succ (μ := μ) hz; omega
  · have := dinf_add_succ (μ := ν) hz; omega
  · have := dinf_add_succ (μ := ν) (dinf_add_succ (μ := μ) hz); omega
  · have := dinf_add_succ (μ := μ) hz; omega

omit [NeZero N] in
/-- **`𝐉` is local**: it agrees within `4` of `x` when the data agree within `5` of `x`. -/
lemma J_agree {Φ Φ' : Quad S N} {x : Fine}
    (hU : ∀ μ z, Blocks.dinf z x ≤ 5 → Φ.U μ z = Φ'.U μ z) (hK : ∀ μ ν z, Blocks.dinf z x ≤ 5 → Φ.K μ ν z = Φ'.K μ ν z)
    (hψ : ∀ z, Blocks.dinf z x ≤ 5 → Φ.ψ z = Φ'.ψ z) (hp : ∀ μ z, Blocks.dinf z x ≤ 5 → Φ.p μ z = Φ'.p μ z) :
    ∀ μ z, Blocks.dinf z x ≤ 4 → Φ.J μ z = Φ'.J μ z := by
  intro μ z hz
  have h0 : Blocks.dinf z x ≤ 5 := hz.trans (by norm_num)
  have hzp : ∀ ν, Blocks.dinf (z + unit _ ν) x ≤ 5 := fun ν => dinf_add_succ hz
  have hzm : ∀ ν, Blocks.dinf (z - unit _ ν) x ≤ 5 := fun ν => dinf_sub_succ hz
  simp only [Quad.J, Ds2, D0, Dfw, Dbw, Config.val, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]
  simp only [hU μ z h0, hψ z h0, hψ _ (hzp μ), hp μ z h0, hK _ _ z h0, fun ν => hK ν μ _ (hzm ν),
    fun ν => hU ν _ (hzm ν)]

omit [NeZero N] in
/-- **Covariance of `𝐉`**. -/
lemma J_gauge (Φ : Quad S N) (u : Fine → GLN) : (Φ.gauge u).J = AdF1 u Φ.J := by
  funext μ x
  have hb : ∀ ν, Dbw (PairConcrete.aC S) (Φ.U.gauge u) ν (fun z => Ad (u z) (Φ.K ν μ z)) x =
      Ad (u x) (Dbw (PairConcrete.aC S) Φ.U ν (Φ.K ν μ) x) := fun ν =>
    congrFun (Dbw_gauge (PairConcrete.aC S) Φ.U u ν (Φ.K ν μ)) x
  have hf : Dfw (PairConcrete.aC S) (Φ.U.gauge u) μ (fun z => Ad (u z) (Φ.ψ z)) x =
      Ad (u x) (Dfw (PairConcrete.aC S) Φ.U μ Φ.ψ x) := congrFun (Dfw_gauge (PairConcrete.aC S) Φ.U u μ Φ.ψ) x
  show (∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) (Φ.U.gauge u) ν (fun z => Ad (u z) (Φ.K ν μ z)) x else 0) +
      Dfw (PairConcrete.aC S) (Φ.U.gauge u) μ (fun z => Ad (u z) (Φ.ψ z)) x + Ad (u x) (Φ.p μ x) =
    Ad (u x) ((∑ ν, if ν ≠ μ then Dbw (PairConcrete.aC S) Φ.U ν (Φ.K ν μ) x else 0) +
      Dfw (PairConcrete.aC S) Φ.U μ Φ.ψ x + Φ.p μ x)
  simp only [hb, hf, Ad_add, Ad_sum, Ad_ite]

omit [NeZero N] in
/-- **`𝐉` is analytic along moves.** -/
lemma J_move_analytic (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun z => (Quad.move U z).J i x) v := by
  obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
  have hV := CoreLean.WalkFamilies.move_val_analyticAt U v
  change AnalyticAt ℂ (fun z => (∑ ν, if ν ≠ i then Dbw (PairConcrete.aC S) (Quad.move U z).U ν (z.2.1 ν i) x else 0) +
    Dfw (PairConcrete.aC S) (Quad.move U z).U i z.2.2.1 x + z.2.2.2 i x) v
  refine ((Finset.analyticAt_fun_sum _ fun ν _ => ?_).add
    (Dfw_analyticAt_of_links (PairConcrete.aC S) hV hψ i x)).add (hp i x)
  by_cases h : ν ≠ i
  · simp only [if_pos h]
    exact Dbw_analyticAt_of_links (PairConcrete.aC S) hV (fun y => hK ν i y) ν x
  · simp only [if_neg h]
    exact analyticAt_const

/-! ### Vanishing of the norm of a source in divergence form -/

omit [NeZero N] in
/-- **The block norm of a source in divergence form vanishes** if its `2`-form and `0`-form vanish on `Δ̃(y)` and its
`1`-form on `Δ(y)`. -/
lemma divKind_vanish3 (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) (s : Dv)
    (h1 : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ∀ μ ν, s.1 μ ν x = 0)
    (h2 : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → s.2.1 x = 0)
    (h3 : ∀ x ∈ (blockOf y : Set Fine), ∀ μ, s.2.2 μ x = 0) :
    (divKind (N := N) (S := S) β).blk U s y = 0 := by
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
    inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have e1 : supSet s.2.2 (blockOf y : Set Fine) ≤ 0 :=
    supSet_le _ _ le_rfl fun x hx => by
      rw [show (fun i => s.2.2 i x) = 0 from funext fun i => h3 x hx i, norm_zero]
  have e2 : supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) ≤ 0 :=
    supSet_le _ _ le_rfl fun x hx => by
      rw [show (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2 x) = 0 from funext fun i => h1 x hx i.1 i.2, norm_zero]
  have e3 : localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y ≤ 0 :=
    Real.sSup_nonpos (by
      rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
      show ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (s.1 k.1 k.2 x') - s.1 k.1 k.2 x‖ ≤ 0
      rw [h1 x hx k.1 k.2, h1 x' hx' k.1 k.2]
      simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero, le_refl])
  have e4 : supSet (fun _ : Unit => s.2.1) (blockTilde y) ≤ 0 :=
    supSet_le _ _ le_rfl fun x hx => by
      rw [show (fun _ : Unit => s.2.1 x) = 0 from funext fun _ => h2 x hx, norm_zero]
  have e5 : localHolder U β (fun _ : Unit => s.2.1) y ≤ 0 :=
    Real.sSup_nonpos (by
      rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
      show ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (s.2.1 x') - s.2.1 x‖ ≤ 0
      rw [h2 x hx, h2 x' hx']
      simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero, le_refl])
  refine le_antisymm ?_ (divKind_blk_nonnegT β U s y)
  change supSet s.2.2 (blockOf y : Set Fine) +
    (SequenceAverages.a0 S * aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y) ≤ 0
  exact add_nonpos e1 (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))

omit [NeZero N] in
/-- `m̃` vanishes at `x` when `λ₂` vanishes within `4` of `x`. -/
lemma mTilde_zero_near (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p J : Form1 N (SequenceAverages.N0 S)) (l : Fine → Mat) (x : Fine)
    (hl : ∀ z, Blocks.dinf z x ≤ 4 → l z = 0) (μ : Fin 4) : mTilde a U K ψ p J l μ x = 0 := by
  have h := mTilde_congr a (U := U) (U' := U) (K := K) (K' := K) (ψ := ψ) (ψ' := ψ) (p := p) (p' := p) (J := J)
    (J' := J) (l := l) (l' := 0) (fun _ _ _ => rfl) hl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) μ
  have z0 : (0 : Form0 N (SequenceAverages.N0 S)) = (0 : ℂ) • (0 : Form0 N (SequenceAverages.N0 S)) := by simp
  rw [h, z0, mTilde_smul, zero_smul]
  rfl

/-! ### The cutoff on `0`-forms of the field kind -/

omit [NeZero N] in
open Classical in
lemma hhF_reads (q : Cube S hM hR) (β : ℝ) (f : Fine → Mat) :
    hhL hD q f = hhL hD q ((fieldKind (N := N) (S := S) β).rest (enl q 4) f) := by
  funext z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z) =
    ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • (if z ∈ enl q 4 then f z else 0))
  split_ifs with hz
  · rfl
  · simp [hWDir_zero_of_not_mem hD hz]

omit [NeZero N] in
lemma hhF_gauge (q : Cube S hM hR) (β : ℝ) (u : Fine → GLN) (f : Fine → Mat) :
    hhL hD q ((fieldKind (N := N) (S := S) β).act u f) = AdF0 u (hhL hD q f) := by
  funext z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • Ad (u z) (f z)) =
    Ad (u z) (((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z))
  rw [Ad_smul, Ad_smul]

/-! ### The three operators -/

/-- `𝒞_□u = (0, h_□²u, 0)`. -/
def CopL (q : Cube S hM hR) : (Fine → Mat) →ₗ[ℂ] Dv where
  toFun u := (0, hhL hD q u, 0)
  map_add' u v := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_add, Prod.fst_add, hhL_add]
  map_smul' c u := by
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.smul_snd, Prod.smul_fst, hhL_smul, RingHom.id_apply]

/-- `𝒩_□λ = (0, c[ψ, h_□²λ], 0)`. -/
def NopL (q : Cube S hM hR) (Φ : Quad S N) (c : ℂ) : (Fine → Mat) →ₗ[ℂ] Dv where
  toFun u := (0, fun x => c • brk (Φ.ψ x) (hhL hD q u x), 0)
  map_add' u v := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, hhL_add, brk_add_right, smul_add]
  map_smul' c' u := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hhL_smul, brk_smul_right, RingHom.id_apply,
      smul_comm c c']

/-- `𝓜_□λ = (i[K, h_□²λ], i[ψ, h_□²λ], ½m̃(h_□²λ))`. -/
def MopL (q : Cube S hM hR) (Φ : Quad S N) : (Fine → Mat) →ₗ[ℂ] Dv where
  toFun u := (fun μ ν x => I • brk (Φ.K μ ν x) (hhL hD q u x), fun x => I • brk (Φ.ψ x) (hhL hD q u x),
    (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (hhL hD q u))
  map_add' u v := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) ?_)
    · simp only [Prod.fst_add, Pi.add_apply, hhL_add, brk_add_right, smul_add]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, hhL_add, brk_add_right, smul_add]
    · simp only [Prod.snd_add, hhL_add, mTilde_add, smul_add]
  map_smul' c u := by
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, hhL_smul, brk_smul_right, RingHom.id_apply, smul_comm I c]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hhL_smul, brk_smul_right, RingHom.id_apply,
        smul_comm I c]
    · simp only [Prod.smul_snd, hhL_smul, mTilde_smul, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

omit [NeZero N] in
lemma CopL_apply (q : Cube S hM hR) (f : Fine → Mat) :
    (LinearMap.toContinuousLinearMap (CopL hD q)) f = ((0 : Form2 N (SequenceAverages.N0 S)), hhL hD q f,
      (0 : Form1 N (SequenceAverages.N0 S))) := by
  rw [LinearMap.coe_toContinuousLinearMap']; rfl

omit [NeZero N] in
lemma NopL_apply (q : Cube S hM hR) (Φ : Quad S N) (c : ℂ) (f : Fine → Mat) :
    (LinearMap.toContinuousLinearMap (NopL hD q Φ c)) f = ((0 : Form2 N (SequenceAverages.N0 S)),
      (fun x => c • brk (Φ.ψ x) (hhL hD q f x)), (0 : Form1 N (SequenceAverages.N0 S))) := by
  rw [LinearMap.coe_toContinuousLinearMap']; rfl

omit [NeZero N] in
lemma MopL_apply (q : Cube S hM hR) (Φ : Quad S N) (f : Fine → Mat) :
    (LinearMap.toContinuousLinearMap (MopL hD q Φ)) f = ((fun μ ν x => I • brk (Φ.K μ ν x) (hhL hD q f x)),
      (fun x => I • brk (Φ.ψ x) (hhL hD q f x)),
      (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (hhL hD q f)) := by
  rw [LinearMap.coe_toContinuousLinearMap']; rfl

/-! ### The families -/

include hD in
/-- **The family `𝒞_□`** on `𝔔^γ_v`, from fields (`0`-forms) to sources in divergence form, `p = 0`, given the frames
of `frame_walk_data` at the quadruples small on `□̃⁹`. -/
theorem C_family {G : GaugeGroup N} {c : ℝ} (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (RW : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (γ : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hFr : ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G c 9 q →
      ∃ V : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x) ∧
        ∀ y : Bp S, VectorBlockTransports S V y 2)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
        ((2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12))) 0 δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
        ((2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12)))
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)) := by
  have hb : 0 ≤ (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * ((S.L : ℝ) ^ 2 + 2 ^ 12) := by
    have := three_le_Cpu S.L; positivity
  refine oneCube_family_near (fieldKind β) (divKind β) _ Subtype.val Subtype.val_injective ω hω _ hb 0 hδ
    (fun U f y => field_nonneg U β (fun _ : Fin 1 => f) y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hMy => ?_) (fun q Φ Φ' _ => rfl) (fun q U v _ => analyticAt_const)
    (fun q Φ u _ _ _ f => ?_)
  · exact congrArg (fun g => ((0 : Form2 N (SequenceAverages.N0 S)), g, (0 : Form1 N (SequenceAverages.N0 S))))
      (hhF_reads hD q.1 β f)
  · rw [CopL_apply]
    exact divKind_vanish3 Φ.U β y _ (fun _ _ _ _ => rfl)
      (fun x hx => hh_zero hD q.1 f (cutoff_far_nbr (hD := hD) hM3 q.1 hy hx (dinf_self_le' x 1)))
      (fun _ _ _ => rfl)
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    obtain ⟨V, hUV, hV⟩ := hFr q.1 Φ q.2 hQ.1
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β (fun _ : Fin 1 => f) y).trans
      (hMy y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    rw [zpow_zero, mul_one]
    exact C_bound hD hM3 hLT hRM3 q.2 Φ.U V hUV hV hβ0 hβ1 f y hy hM0
      (fun y' hy' hd => hMy y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd))
  · rw [CopL_apply, CopL_apply]
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x =>
        show (0 : Mat) = Ad (u x) 0 by simp [Ad])
      (Prod.ext ?_ (funext fun μ => funext fun x => show (0 : Mat) = Ad (u x) 0 by simp [Ad]))
    exact hhF_gauge hD q.1 β u f

include hD in
/-- **The family `𝒩_□`** on `𝔔^γ_v`, from fields (`0`-forms) to sources in divergence form, `p = −2`. -/
theorem N_family {G : GaugeGroup N} {c : ℝ} (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (RW : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ}
    (hγ : 0 ≤ γ) {δ : ℝ} (hδ : 0 ≤ δ) (cN : ℂ)
    (hFr : ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G c 9 q →
      ∃ V : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x) ∧
        ∀ y : Bp S, VectorBlockTransports S V y 2)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ)) (-2) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (NopL hD q.1 Φ cN)) := by
  have hb : 0 ≤ ‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ := by
    unfold commK; have := three_le_Cpu S.L; positivity
  refine oneCube_family_near (fieldKind β) (divKind β) _ Subtype.val Subtype.val_injective ω hω _ hb (-2) hδ
    (fun U f y => field_nonneg U β (fun _ : Fin 1 => f) y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hMy => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · rw [NopL_apply, NopL_apply, ← hhF_reads hD q.1 β f]
  · rw [NopL_apply]
    refine divKind_vanish3 Φ.U β y _ (fun _ _ _ _ => rfl) (fun x hx => ?_) (fun _ _ _ => rfl)
    show cN • brk (Φ.ψ x) (hhL hD q.1 f x) = 0
    rw [show hhL hD q.1 f x = 0 from
      hh_zero hD q.1 f (cutoff_far_nbr (hD := hD) hM3 q.1 hy hx (dinf_self_le' x 1))]
    simp [brk]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    obtain ⟨V, hUV, hV⟩ := hFr q.1 Φ q.2 hQ.1
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β (fun _ : Fin 1 => f) y).trans
      (hMy y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact N_bound hD hM3 hLT hRM3 q.2 Φ V hUV hV hβ0 hβ1 hγ hQ.2 cN f y hy hM0
      (fun y' hy' hd => hMy y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd))
  · refine ContinuousLinearMap.ext fun f => ?_
    rw [NopL_apply, NopL_apply]
    refine Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
    show cN • brk (Φ.ψ x) (hhL hD q.1 f x) = cN • brk (Φ'.ψ x) (hhL hD q.1 f x)
    rcases near_or_far hD q.1 x with hn | hf
    · rw [(agree_of_eqOn hEq hn).2.2.1 x (dinf_self_le' x 4)]
    · rw [show hhL hD q.1 f x = 0 from hh_zero hD q.1 f (hf x (dinf_self_le' x 4))]
      simp [brk]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨-, hψ, -⟩ := move_data_analytic v
    show AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      ((0 : Form2 N (SequenceAverages.N0 S)), (fun x => cN • brk (v'.2.2.1 x) (hhL hD q.1 f x)),
        (0 : Form1 N (SequenceAverages.N0 S)))) v
    exact analyticAt_const.prod ((analyticAt_pi_iff.2 fun x =>
      (CoreLean.SFAnalytic.brk_analyticAt (hψ x) analyticAt_const).const_smul (c := cN)).prod analyticAt_const)
  · rw [NopL_apply, NopL_apply]
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x =>
        show (0 : Mat) = Ad (u x) 0 by simp [Ad])
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => show (0 : Mat) = Ad (u x) 0 by simp [Ad]))
    show cN • brk (Ad (u x) (Φ.ψ x)) (hhL hD q.1 ((fieldKind β).act u f) x) =
      Ad (u x) (cN • brk (Φ.ψ x) (hhL hD q.1 f x))
    rw [hhF_gauge, Ad_smul, CoreLean.Ad_brk]
    rfl

include hD in
/-- **The family `𝓜_□`** on `𝔔^γ_v`, from fields (`0`-forms) to sources in divergence form, `p = −2`. -/
theorem M_family {G : GaugeGroup N} {c : ℝ} (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (RW : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ}
    (hγ : 0 ≤ γ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hFr : ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G c 9 q →
      ∃ V : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x) ∧
        ∀ y : Bp S, VectorBlockTransports S V y 2)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (2 + (S.L : ℝ) ^ 2))) * ((2 * commK S * (S.L : ℝ) ^ 2 + mtK S) * γ)) (-2) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (2 + (S.L : ℝ) ^ 2))) * ((2 * commK S * (S.L : ℝ) ^ 2 + mtK S) * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (MopL hD q.1 Φ)) := by
  have hb : 0 ≤ (2 * commK S * (S.L : ℝ) ^ 2 + mtK S) * γ := by
    have hK0 : 0 ≤ commK S := by unfold commK; have := three_le_Cpu S.L; positivity
    have hmt0 : 0 ≤ mtK S := by unfold mtK; have := three_le_Cpu S.L; positivity
    positivity
  refine oneCube_family_near (fieldKind β) (divKind β) _ Subtype.val Subtype.val_injective ω hω _ hb (-2) hδ
    (fun U f y => field_nonneg U β (fun _ : Fin 1 => f) y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hMy => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · exact congrArg (fun g => ((fun μ ν x => I • brk (Φ.K μ ν x) (g x)), (fun x => I • brk (Φ.ψ x) (g x)),
      (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g)) (hhF_reads hD q.1 β f)
  · have hx0 : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → hhL hD q.1 f x = 0 := fun x hx =>
      hh_zero hD q.1 f (cutoff_far_nbr (hD := hD) hM3 q.1 hy hx (dinf_self_le' x 1))
    rw [MopL_apply]
    refine divKind_vanish3 Φ.U β y _ (fun x hx μ ν => ?_) (fun x hx => ?_) (fun x hx μ => ?_)
    · show I • brk (Φ.K μ ν x) (hhL hD q.1 f x) = 0
      rw [hx0 x hx]; simp [brk]
    · show I • brk (Φ.ψ x) (hhL hD q.1 f x) = 0
      rw [hx0 x hx]; simp [brk]
    · show (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (hhL hD q.1 f) μ x = 0
      rw [mTilde_zero_near _ _ _ _ _ _ (hhL hD q.1 f) x
        (fun z hz => hh_zero hD q.1 f (far_ball_zero hD q.2 y hy hx hz)) μ, smul_zero]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    obtain ⟨V, hUV, hV⟩ := hFr q.1 Φ q.2 hQ.1
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β (fun _ : Fin 1 => f) y).trans
      (hMy y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact M_bound hD hM3 hLT hRM3 q.2 Φ V hUV hV hβ0 hβ1 hγ hQ.2 f y hy hM0
      (fun y' hy' hd => hMy y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd))
  · refine ContinuousLinearMap.ext fun f => ?_
    rw [MopL_apply, MopL_apply]
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_))
    · show I • brk (Φ.K μ ν x) (hhL hD q.1 f x) = I • brk (Φ'.K μ ν x) (hhL hD q.1 f x)
      rcases near_or_far hD q.1 x with hn | hf
      · rw [(agree_of_eqOn hEq hn).2.1 μ ν x (dinf_self_le' x 4)]
      · rw [show hhL hD q.1 f x = 0 from hh_zero hD q.1 f (hf x (dinf_self_le' x 4))]
        simp [brk]
    · show I • brk (Φ.ψ x) (hhL hD q.1 f x) = I • brk (Φ'.ψ x) (hhL hD q.1 f x)
      rcases near_or_far hD q.1 x with hn | hf
      · rw [(agree_of_eqOn hEq hn).2.2.1 x (dinf_self_le' x 4)]
      · rw [show hhL hD q.1 f x = 0 from hh_zero hD q.1 f (hf x (dinf_self_le' x 4))]
        simp [brk]
    · show (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (hhL hD q.1 f) μ x =
        (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ'.U Φ'.K Φ'.ψ Φ'.p Φ'.J (hhL hD q.1 f) μ x
      rcases near_or_far8 hD q.1 x with hn | hf
      · obtain ⟨hU, hK, hψ, hp⟩ := agree5 (x := x) hEq (fun w hw => hn w (by omega))
        have hJ := J_agree hU hK hψ hp
        rw [mTilde_congr (PairConcrete.aC S) (fun ν z hz => hU ν z (by omega)) (fun _ _ => rfl)
          (fun ν κ z hz => hK ν κ z (by omega)) (fun z hz => hψ z (by omega)) (fun ν z hz => hp ν z (by omega)) hJ μ]
      · have hl : ∀ z, Blocks.dinf z x ≤ 4 → hhL hD q.1 f z = 0 := fun z hz => hh_zero hD q.1 f (hf z hz)
        rw [mTilde_zero_near _ _ _ _ _ _ _ x hl μ, mTilde_zero_near _ _ _ _ _ _ _ x hl μ]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
    show AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      ((fun μ ν x => I • brk (v'.2.1 μ ν x) (hhL hD q.1 f x)), (fun x => I • brk (v'.2.2.1 x) (hhL hD q.1 f x)),
        (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) (Quad.move U v').U v'.2.1 v'.2.2.1 v'.2.2.2 (Quad.move U v').J
          (hhL hD q.1 f))) v
    refine (analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => ?_).prod
      ((analyticAt_pi_iff.2 fun x => ?_).prod ?_)
    · exact (CoreLean.SFAnalytic.brk_analyticAt (hK μ ν x) analyticAt_const).const_smul (c := I)
    · exact (CoreLean.SFAnalytic.brk_analyticAt (hψ x) analyticAt_const).const_smul (c := I)
    · exact (vxa_mTilde (PairConcrete.aC S) (V := fun z => (Quad.move U z).U) (l := fun _ => hhL hD q.1 f)
        (K := fun z => z.2.1) (ψ := fun z => z.2.2.1) (p := fun z => z.2.2.2) (J := fun z => (Quad.move U z).J)
        (q := v) (CoreLean.WalkFamilies.move_val_analyticAt U v) (fun _ => analyticAt_const) hK hψ hp
        (fun i x => J_move_analytic U v i x)).const_smul (c := (1 / 2 : ℂ))
  · rw [MopL_apply, MopL_apply]
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_))
    · show I • brk (Ad (u x) (Φ.K μ ν x)) (hhL hD q.1 ((fieldKind β).act u f) x) =
        Ad (u x) (I • brk (Φ.K μ ν x) (hhL hD q.1 f x))
      rw [hhF_gauge, Ad_smul, CoreLean.Ad_brk]
      rfl
    · show I • brk (Ad (u x) (Φ.ψ x)) (hhL hD q.1 ((fieldKind β).act u f) x) =
        Ad (u x) (I • brk (Φ.ψ x) (hhL hD q.1 f x))
      rw [hhF_gauge, Ad_smul, CoreLean.Ad_brk]
      rfl
    · show (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) (Φ.U.gauge u) (AdF2 u Φ.K) (AdF0 u Φ.ψ) (AdF1 u Φ.p)
          (Φ.gauge u).J (hhL hD q.1 ((fieldKind β).act u f)) μ x =
        Ad (u x) ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J (hhL hD q.1 f) μ x)
      rw [J_gauge, hhF_gauge, mTilde_gauge, Ad_smul]

end WalkFamilies
end CoreLean

end
