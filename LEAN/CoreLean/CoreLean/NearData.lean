module

public import CoreLean.NearSetting
public import CoreLean.CubeWBound
public import CoreLean.CubeZGood
public import CoreLean.CubeSmallField
public import CoreLean.P3B19
public import CoreLean.LayerBonds2
public import CoreLean.LevelsBridge

@[expose] public section

/-! # `prop:near-pairs`, NP2: the size of `𝔥` on the layers of the order `j`

Proof of `prop:near-pairs`, "The gauge of the cube and the data": "Let `c` be a bond of a layer `i` of `𝖲_j` … whose
points lie in layers of `𝖲_{n+1}` of the indices at least `i − 1`. Hence `a_i‖𝔥‖_{∞,𝖡_c} ⩽ 2LC₁₇Mα'₀`." On the bonds of
`Ω_i(𝖲_j)` the bound holds without the factor: the domains of `𝖲_j` and `𝖲_{n+1}` of an index `i ⩽ j` are the same
(`minimalSeq_Ω`), so that a site of `Ω_i(𝖲_j)` has the scale at least `i` in `𝖲_{n+1}`, the block spacing there is at
least `a_i` (`spacing_le_of_sc`), and `a_i‖𝔥(x)‖ ⩽ ‖𝔥‖_{∞,*}` (`le_landauValueNorm` with the weight `1`): `near_h_layer`.
The data: `a₀A(𝐀) = Ψ(a₀𝐀, a₀𝔥)` (`lem:product`), so that `‖A(𝐀)‖ ⩽ 9‖𝐀‖ + ‖𝔥‖` where `a₀‖𝐀‖, a₀‖𝔥‖ ⩽ 1/32`
(`norm_psi_le9`): `nearA_eq_psi`, `norm_nearA_le`.
`A(𝐀) ∈ 𝔤^c` (`psi_mem`, `nearA_mem`), and the deviation `B(𝐀)` of `e^{ia₀A(𝐀)}` from the trivial configuration is
defined, in `𝔤^c`, and at most `K·L(9α₂ + β)` (`supportDeviation_bound_lieC` with the plaquettes `0` of the trivial real
part and the layer bounds `a_i‖A(𝐀)‖ ⩽ 9α₂ + β`): `nearB_bound`.
* `near_Ω_sub`, `near_h_layer`, `nearA_eq_psi`, `norm_nearA_le`, `nearA_mem`, `nearB_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The domains of the minimal sequences of `□₀` of the orders `j ⩽ n + 1` and `n + 1` agree up to the index `j`.** -/
theorem near_Ω_sub {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (hjn : j ≤ n + 1) (i : ℕ) :
    (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω i ⊆
      (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Ω i := by
  rcases le_or_gt i j with hij | hij
  · rw [minimalSeq_Ω hj Q.mc_le hij, minimalSeq_Ω hn Q.mc_le (hij.trans hjn)]
    exact subset_rfl
  · rw [minimalSeq_Ω_of_lt hj Q.mc_le hij]
    exact empty_subset _

/-- **`a_i‖𝔥‖ ⩽ ‖𝔥‖_{∞,*}` on the bonds of `Ω_i(𝖲_j)`.** -/
theorem near_h_layer {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (hjn : j ≤ n + 1) (h : Form1 N (SequenceAverages.N0 S))
    {β : ℝ} (hβ : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) h ≤ β) :
    ∀ i (b : Fin 4 × Site (SequenceAverages.N0 S)),
      b ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      sp S.L S.k i * ‖h b.1 b.2‖ ≤ β := by
  intro i b hb
  let D := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)
  have hx : D.ef b.2 ∈ D.Ω i := near_Ω_sub S Q hn k hj hjn i hb.1.1
  have hsc : i ≤ D.toDomSeq.sc b.2 := (D.toDomSeq.mem_iff b.2 i).1 ((mem_toDomSeq_Ω D).2 hx)
  have hs := spacing_le_of_sc D hsc
  have hle := le_landauValueNorm (S := D) (fun _ => 1) (-1) h b.1 b.2
  rw [neg_neg, Real.rpow_one] at hle
  simp only [landauSiteWeight, one_mul] at hle
  have e : sp S.L S.k i = a0 D * (D.L : ℝ) ^ i := by
    show (S.L : ℝ) ^ i * eta S.L S.k = eta S.L S.k * (S.L : ℝ) ^ i
    ring
  calc sp S.L S.k i * ‖h b.1 b.2‖ = (a0 D * (D.L : ℝ) ^ i) * ‖h b.1 b.2‖ := by rw [e]
    _ ≤ vectorBlockSpacing D b.2 * ‖h b.1 b.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ _ := hle
    _ ≤ landauFieldNorm (S := D) (fun _ _ => 1) (fun _ => 1) h := le_max_left _ _
    _ ≤ β := hβ

/-- **`A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)`** (`lem:product`, `psi_eq_Log`). -/
theorem nearA_eq_psi (S : SeqDom) (h A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    nearA h A μ x = (aC S)⁻¹ • psi (aC S • A μ x) (aC S • h μ x) := by
  unfold nearA
  rw [psi_eq_Log, smul_smul, smul_smul, smul_smul, mul_inv_rev]
  rfl

/-- **`‖A(𝐀)‖ ⩽ 9‖𝐀‖ + ‖𝔥‖`** where `a₀‖𝐀‖, a₀‖𝔥‖ ⩽ 1/32` (`norm_psi_le9`). -/
theorem norm_nearA_le (S : SeqDom) (h A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hA : a0 S * ‖A μ x‖ ≤ 1 / 32) (hh : a0 S * ‖h μ x‖ ≤ 1 / 32) :
    ‖nearA h A μ x‖ ≤ 9 * ‖A μ x‖ + ‖h μ x‖ := by
  have ha := a0_pos S
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hA' : ‖aC S • A μ x‖ ≤ 1 / 32 := by rw [norm_smul, hn]; exact hA
  have hh' : ‖aC S • h μ x‖ ≤ 1 / 32 := by rw [norm_smul, hn]; exact hh
  have hP := CubeSmallField.norm_psi_le9 hA' hh'
  rw [norm_smul, hn, norm_smul, hn] at hP
  rw [nearA_eq_psi, norm_smul, norm_inv, hn, inv_mul_le_iff₀ ha]
  linarith only [hP]

/-- `A(𝐀)` lies in `𝔤^c` where `𝐀` and `𝔥` do and `a₀‖𝐀‖, a₀‖𝔥‖ ⩽ 1/32` (`psi_mem`). -/
theorem nearA_mem {hG : G.LieInput} (S : SeqDom) (h A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hAl : A μ x ∈ G.lieC) (hhl : h μ x ∈ G.lieC)
    (hA : a0 S * ‖A μ x‖ ≤ 1 / 32) (hh : a0 S * ‖h μ x‖ ≤ 1 / 32) : nearA h A μ x ∈ G.lieC := by
  have ha := a0_pos S
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h1 : aC S • A μ x ∈ G.lieC := (G.lieCSubmodule hG).smul_mem (aC S) hAl
  have h2 : aC S • h μ x ∈ G.lieC := (G.lieCSubmodule hG).smul_mem (aC S) hhl
  have hs : ‖aC S • A μ x‖ + ‖aC S • h μ x‖ < 1 / 10 := by
    rw [norm_smul, norm_smul, hn]; linarith
  rw [nearA_eq_psi]
  exact (G.lieCSubmodule hG).smul_mem _ (psi_mem hG h1 h2 hs)

/-- **The data `B(𝐀)`**: under `‖𝔥‖_{∞,*} ⩽ β` and `a_n‖𝐀‖_∞ ⩽ α₂` on `□₀`, with values in `𝔤^c`, the deviation is
defined, lies in `𝔤^c`, and `‖B(𝐀)‖_∞ ⩽ K·L(9α₂ + β)` (`supportDeviation_bound_lieC` at the trivial real part with the
form `A(𝐀)`, whose layer bounds are `a_i‖A(𝐀)‖ ⩽ 9a_n‖𝐀‖ + a_i‖𝔥‖`, `norm_nearA_le`, `near_h_layer`). -/
theorem nearB_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (β α₂ : ℝ), 0 ≤ β → 0 < α₂ → 32 * (9 * α₂ + β) ≤ 1 →
      (S.L : ℝ) * (9 * α₂ + β) ≤ c → K * ((S.L : ℝ) * (9 * α₂ + β)) < Real.log 2 →
      (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α₂ →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
          (nearOne S Q n k j hj)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) ∧
        ‖nearB Q n k j hj h A‖ ≤ K * ((S.L : ℝ) * (9 * α₂ + β)) ∧
        ∀ cb, nearB Q n k j hj h A cb ∈ G.lieC := by
  obtain ⟨c, K, hc, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc h₀ hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α₂ hβ hα₂ hsmall hLc hlog hAl hhl hland hAsup
  have ha := a0_pos S
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  -- the bounds of `𝐀` and `𝔥` at the bonds of `□₀`
  have hAb : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖A μ x‖ ≤ α₂ := fun μ x hx => by
    have h1 : ‖A μ x‖ ≤ sup1On S (cube0 S n k) A :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
    exact (mul_le_mul_of_nonneg_left h1 (Lattices.sp_pos S.Lpos n).le).trans hAsup
  have hhb : ∀ i (b : Fin 4 × Site (SequenceAverages.N0 S)),
      b ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) → sp S.L S.k i * ‖h b.1 b.2‖ ≤ β :=
    near_h_layer S Q hn k hj (by omega) h hland
  -- `a₀‖·‖ ⩽ 1/32` at every bond of `□₀`: the layer `0`
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have hA32 : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → a0 S * ‖A μ x‖ ≤ 1 / 32 := fun μ x hx => by
    have h1 := hAb μ x hx
    have h2 : a0 S ≤ sp S.L S.k n := ha0 ▸ sp_mono (S := S) (Nat.zero_le n)
    nlinarith only [h1, h2, norm_nonneg (A μ x), hsmall, hβ, hα₂]
  have hh32 : ∀ b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k),
      a0 S * ‖h b.val.1 b.val.2‖ ≤ 1 / 32 := fun b => by
    have hb0 : b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω 0 ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) := by
      refine ⟨⟨?_, b.2.1⟩, ⟨?_, b.2.2⟩⟩ <;> simp [(nearT S Q n k j hj).Ω_zero]
    have h1 := hhb 0 b.val hb0
    rw [← ha0] at h1
    linarith only [h1, hsmall, hα₂]
  -- the form `A(𝐀)` on the bonds of `□₀`
  let A' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
    fun b => nearA h A b.val.1 b.val.2
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A _ _ (hAl _ _) (hhl _ _) (hA32 _ _ b.2) (hh32 b)
  have hlayer : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖A' b‖ ≤ 9 * α₂ + β := by
    intro i b hb
    -- a bond of `Ω_i(𝖲_j)` has `i ⩽ j ⩽ n`
    have hin : i ≤ n := by
      by_contra hlt
      have := hb.1.1
      rw [show (nearT S Q n k j hj).Ω i = ∅ from hempty i (by omega)] at this
      exact this
    have hspi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := norm_nearA_le S h A b.val.1 b.val.2 (hA32 _ _ b.2) (hh32 b)
    have h2 : sp S.L S.k i * ‖A b.val.1 b.val.2‖ ≤ α₂ :=
      (mul_le_mul_of_nonneg_right (sp_mono (S := S) hin) (norm_nonneg _)).trans (hAb _ _ b.2)
    have h3 := hhb i b.val hb
    calc sp S.L S.k i * ‖A' b‖ ≤ sp S.L S.k i * (9 * ‖A b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
          mul_le_mul_of_nonneg_left h1 hspi.le
      _ = 9 * (sp S.L S.k i * ‖A b.val.1 b.val.2‖) + sp S.L S.k i * ‖h b.val.1 b.val.2‖ := by ring
      _ ≤ 9 * α₂ + β := by linarith only [h2, h3]
  -- the trivial real part
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = fun _ _ => 1 := by
    funext μ x
    unfold supportedConfigValue nearOne restrictSupport
    split_ifs <;> rfl
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤
        0 * (a0 (nearT S Q n k j hj) / sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := by
    intro i μ ν x _ _
    rw [hone, zero_mul]
    exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
      LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hmove : restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) = supportMove (nearOne S Q n k j hj) A' := by
    funext b
    show expU (Complex.I • (aC S • nearA h A b.val.1 b.val.2)) * 1 =
      expU ((Complex.I * aC (nearT S Q n k j hj)) • nearA h A b.val.1 b.val.2) * 1
    rw [smul_smul]
    rfl
  have hD := hDev (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k) hSh hcol hRM hmT
    (nearOne S Q n k j hj) (fun b => by rw [show nearOne S Q n k j hj b = 1 from rfl]; exact G.carrier.one_mem)
    A' hA'l 0 (9 * α₂ + β) le_rfl (by positivity) (by rw [mul_zero]; exact hc.le) hLc hlog hPl hlayer
  unfold nearB
  rw [hmove]
  exact hD

end RetainedSmallField
end CoreLean

end
