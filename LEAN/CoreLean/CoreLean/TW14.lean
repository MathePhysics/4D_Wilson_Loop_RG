module

public import CoreLean.LocalUnitsIIIFamily
public import CoreLean.WalkTA6d
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:transposed-walks`(iii): the terms of positive length

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10166). The term of a reversed walk of positive length
is `(-1)^n E'_{□_n}⋯E'_{□_1}(F_□Δ_𝐔f)`, and `F_□Δ_𝐔f = Σ_{z ∈ 𝐁 near □} F_□Δ_𝐔f_z` (`mu_zero`). For inputs `μ_z` with
the profile `[μ_z]_p ≤ A₀e^{-(ρ+λ)d(z, p)}a_zY_z` the scales are compared through `pow_sc_le_dF`
(`a_z ≤ L²a_ye^{λd(y, p)}e^{λd(p, z)}`), the chain of transposed factors by `transposed_profile`, and the output by
`output_stage` (`pos_generic`): the factor `a_y` of the output is that of the conversion, so that the exponent is `0`.
* `nrmB_le_divKind'`, `aB_conv`, `pos_generic`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The block norm of the `0`-form component of a source in divergence form**: `[s₂]_z ≤ a₀a_z[s]_z`. -/
lemma nrmB_le_divKind' (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (z : Bp S) :
    nrmB S s.2.1 z ≤ SequenceAverages.a0 S * aB S z * (divKind (N := N) (S := S) β).blk U s z := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (divKind (N := N) (S := S) β).blk U s z := ⟨_, rfl⟩
  rw [← hMdef]
  have h0 : 0 ≤ M := hMdef ▸ divKind_blk_nonneg β U s z
  have hparts := divKind_parts β U s z (M := M) hMdef.ge
  have ha := mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)
  refine nrmB_le_of (mul_nonneg ha.le h0) fun x hx => ?_
  have hxt : x ∈ blockTilde z := by
    have h1 : (Blocks.dinf x z.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc z.1 := SFBounds.dinf_lt_of_blk (S := S) hx
    have h2 : Blocks.dinf x z.1 < S.L ^ S.toDomSeq.sc z.1 := by exact_mod_cast h1
    exact h2
  exact hparts.2.2.1 x hxt

omit [NeZero N] in
/-- **The comparison of the scales along `y → p → z`**: `a_z ≤ L²a_ye^{λd(y, p)}e^{λd(p, z)}`. -/
lemma aB_conv (y p z : Bp S) :
    aB S z ≤ (S.L : ℝ) ^ 2 * aB S y *
      Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1) *
      Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF p.1 z.1) := by
  have h1 := (pow_sc_le_dF S p.1 z.1).1
  have h2 := (pow_sc_le_dF S y.1 p.1).1
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hE := (Real.exp_pos (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF p.1 z.1)).le
  change (S.L : ℝ) ^ S.toDomSeq.sc z.1 ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * _ * _
  calc (S.L : ℝ) ^ S.toDomSeq.sc z.1
      ≤ S.L * (S.L : ℝ) ^ S.toDomSeq.sc p.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF p.1 z.1) := h1
    _ ≤ S.L * (S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 p.1)) *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF p.1 z.1) := by gcongr
    _ = _ := by ring

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **A transposed walk term of positive length with an input of a given profile**, at a configuration with frames of
the cubes of the walk: for inputs `μ_z`, `z ∈ 𝐁` near `□`, vanishing off the points near `□` and with
`[μ_z]_p ≤ A₀e^{-(ρ+λ)d(z, p)}a_zY_z`, the block norm at `y` of `(0, c(-1)ⁿE'_{□_n}⋯E'_{□_1}Σ_zμ_z, 0)` is at most
`K_out(Bc')^m c'A₀L²a₀^{-1}Σ_z e^{-(ρ-λ)D_z/2}Y_z`. -/
theorem pos_generic (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vn : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD))
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q qn : Cube S hM hR) (m : List (Cube S hM hR)) (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hUVn : ∀ μ x, x ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 →
      x + unit _ μ ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 → U μ x = Vn μ x)
    (hDatan : RetainedScalarWalkData S hM hR hme heM hD Vn α) (hVTn : ∀ y : Bp S, VectorBlockTransports S Vn y 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρε : 0 < ρ - ε)
    (hρδ : ρ ≤ dsf0 S) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (cc : ℂ) (μ : Bp S → Fine → Mat) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (Y : Bp S → ℝ) (hY : ∀ z, 0 ≤ Y z)
    (hμ0 : ∀ z ∈ ptsB hM hR q, ∀ p, p ∉ ptsB hM hR q → nrmB S (μ z) p = 0)
    (hμ : ∀ z ∈ ptsB hM hR q, ∀ p ∈ ptsB hM hR q,
      nrmB S (μ z) p ≤ A₀ * (Real.exp (-((ρ + ε) * S.dF z.1 p.1)) * (aB S z * Y z)))
    (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q,
      WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        cc • scalarDirichletTransposeFactor hM hR hme heM hD U qn
          (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m
            (∑ z ∈ ptsB hM hR q, μ z)),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      ‖cc‖ * (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * (A₀ * (S.L : ℝ) ^ 2)) * (SequenceAverages.a0 S)⁻¹ *
        ∑ z ∈ ptsB hM hR q, Real.exp (-((ρ - ε) / 2 * Dω z)) * Y z := by
  classical
  have hds := dsf0_pos S
  have hε : 0 ≤ ε := hεdef ▸ div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  set F := fun (r : Cube S hM hR) (w : Fine → Mat) => scalarDirichletTransposeFactor hM hR hme heM hD U r w
  let w := fun z : Bp S => WalksG.applyE F m (μ z)
  have hterm : scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (∑ z ∈ ptsB hM hR q, μ z)) =
      ∑ z ∈ ptsB hM hR q, scalarDirichletTransposeFactor hM hR hme heM hD U qn (w z) := by
    rw [applyE_sum (fun r => scalarDirichletTransposeFactor hM hR hme heM hD U r), map_sum]
  change (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
    cc • scalarDirichletTransposeFactor hM hR hme heM hD U qn (WalksG.applyE F m (∑ z ∈ ptsB hM hR q, μ z)),
    (0 : Form1 N (SequenceAverages.N0 S))) y ≤ _
  rw [hterm]
  have hout := output_stage hM hR hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond qn
    hUVn hDatan hVTn hβ₀ hβ₁ hB hCoef hK0 hK cc (ptsB hM hR q) w y
  refine hout.trans ?_
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hρδ' : ρ ≤ dsf0 S := hρδ
  -- the profiles of the pieces
  have hprof : ∀ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn, Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      (B * c) ^ m.length * (c * (A₀ * (S.L : ℝ) ^ 2 * aB S y) * Y z) * Real.exp (-((ρ - ε) / 2 * Dω z)) := by
    intro z hz
    refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ' (S.dF_nonneg _ _)))) (nrmB_nonneg _ _)).trans ?_
    have hA0 : 0 ≤ A₀ * (S.L : ℝ) ^ 2 * aB S y := mul_nonneg (mul_nonneg hA₀ (by positivity)) (aB_pos S y).le
    have hmu2 : ∀ p ∈ ptsB hM hR q, nrmB S (μ z) p ≤
        (A₀ * (S.L : ℝ) ^ 2 * aB S y) * Real.exp (ε * S.dF y.1 p.1) * Real.exp (-(ρ * S.dF z.1 p.1)) * Y z := by
      intro p hp
      refine (hμ z hz p hp).trans ?_
      have hc := aB_conv y p z
      rw [← hεdef, S.dF_comm p.1 z.1] at hc
      have hYz := hY z
      have he : Real.exp (-((ρ + ε) * S.dF z.1 p.1)) * Real.exp (ε * S.dF z.1 p.1) =
          Real.exp (-(ρ * S.dF z.1 p.1)) := by rw [← Real.exp_add]; ring_nf
      calc A₀ * (Real.exp (-((ρ + ε) * S.dF z.1 p.1)) * (aB S z * Y z))
          ≤ A₀ * (Real.exp (-((ρ + ε) * S.dF z.1 p.1)) * ((S.L : ℝ) ^ 2 * aB S y *
            Real.exp (ε * S.dF y.1 p.1) * Real.exp (ε * S.dF z.1 p.1) * Y z)) := by gcongr
        _ = (A₀ * (S.L : ℝ) ^ 2 * aB S y) * Real.exp (ε * S.dF y.1 p.1) *
            (Real.exp (-((ρ + ε) * S.dF z.1 p.1)) * Real.exp (ε * S.dF z.1 p.1)) * Y z := by ring
        _ = _ := by rw [he]
    have hP := transposed_profile hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef
      (ρ := ρ) (ε := ε) (c := c) hε hρε hρδ' hsum qn q m hfr (μ z) y z hA0 (hY z) (hμ0 z hz) hmu2 (Dω z)
      (hDω z hz)
    exact hP
  have hsumz : ∑ z ∈ ptsB hM hR q, ∑ p ∈ ptsB hM hR qn,
        Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w z) p ≤
      ∑ z ∈ ptsB hM hR q, (B * c) ^ m.length * (c * (A₀ * (S.L : ℝ) ^ 2 * aB S y) * Y z) *
        Real.exp (-((ρ - ε) / 2 * Dω z)) := Finset.sum_le_sum hprof
  have hKout : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) := by
    have := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    positivity
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (‖cc‖ *
      (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B))) :=
    mul_nonneg (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
      (mul_nonneg (norm_nonneg _) hKout)
  refine (mul_le_mul_of_nonneg_left hsumz ha).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have ha0 := (SequenceAverages.a0_pos S).ne'
  have haB := (aB_pos S y).ne'
  field_simp

end CoreLean.WalkFamilies
