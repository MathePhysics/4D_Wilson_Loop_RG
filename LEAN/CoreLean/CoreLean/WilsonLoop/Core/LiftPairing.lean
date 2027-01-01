module

public import CoreLean.NC5a
public import CoreLean.WilsonLoop.Core.BondLiftAdjoint
public import CoreLean.WilsonLoop.Core.BondLiftLocality
public import CoreLean.WilsonLoop.Core.CompositeLiftVariation

/-!
# The pairing of the lift of a datum with a current in divergence form

Core, the proof of `lem:cut-source-size` ("`R³‖μ‖_∞ ≤ Cr`"): the datum `μ(c)` of a bond `c` is the pairing of the current `J = D^*K + p` with the lift of a matrix on `c`. Summation by parts moves the divergence to the covariant differences of the lift along the face, which are one power of the unit smaller than its values.

* `norm_pairForm1_divergence_le`: the summation by parts.
* `SequenceOperators.exists_norm_bondLiftAdjoint_le`: the bound of `μ(c)`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The configuration `e^{iX}` is within `2η` of `1`. -/
theorem norm_UX_sub_one_le {n : ℕ} [NeZero n] {X : Form1 N n} {η : ℝ} (hX : ‖X‖ ≤ η) (hη : η ≤ 1) (ν : Fin 4) (z : Site n) : ‖(RelativeAverage.UX X ν z : Mat) - 1‖ ≤ 2 * η := by
  have h₁ : RelativeAverage.UX X ν z = expU (Complex.I • X ν z) := by rw [RelativeAverage.UX, AverageHolo.moveC, RelativeAverage.oneC, mul_one]
  have h₂ : ‖Complex.I • X ν z‖ ≤ η := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((norm_le_pi_norm (X ν) z).trans (norm_le_pi_norm X ν)).trans hX
  have h₃ := RetainedUnit.exp_small_bound (norm_nonneg (Complex.I • X ν z)) (h₂.trans hη)
  have h₄ : ‖Complex.I • X ν z‖ ^ 2 ≤ ‖Complex.I • X ν z‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) (h₂.trans hη)
  rw [h₁, expU_val]
  exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • X ν z)).trans (by linarith only [h₂, h₃, h₄])

/-- The variation with the trivial transports against the covariant variation at a configuration near `1`. -/
theorem covVariation_one_le [NeZero N] {n : ℕ} [NeZero n] {V : Config N n} {e : ℝ} (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ e) (he : e ≤ 1 / 2) (B : Form1 N n) : covVariation 1 B ≤ covVariation V B + 16 * e * formSum B := by
  have he₀ : 0 ≤ e := (norm_nonneg _).trans (hV 0 0)
  unfold covVariation formSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  have h₁ (ν : Fin 4) : ∑ z, ‖Ad ((1 : Config N n) ν z) (B μ (z + unit n ν)) - B μ z‖ ≤ ∑ z, ‖Ad (V ν z) (B μ (z + unit n ν)) - B μ z‖ + 4 * e * ∑ z, ‖B μ z‖ := by
    have h₂ : ∑ z, ‖B μ (z + unit n ν)‖ = ∑ z, ‖B μ z‖ := Equiv.sum_comp (Equiv.addRight (unit n ν)) fun z ↦ ‖B μ z‖
    rw [← h₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have h₃ := WilsonLoop.norm_Ad_sub_le_of_near he (hV ν z) (B μ (z + unit n ν))
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (B μ (z + unit n ν)) (Ad (V ν z) (B μ (z + unit n ν))) (B μ z)
    rw [norm_sub_rev] at h₃
    rw [Pi.one_apply, Pi.one_apply, Ad_one]
    linarith only [h₃, h₄]
  refine (Finset.sum_le_sum fun ν _ ↦ h₁ ν).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h₂ : ((Finset.univ.filter fun ν : Fin 4 ↦ ν ≠ μ).card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have h₃ : 0 ≤ 4 * e * ∑ z, ‖B μ z‖ := by positivity
  linarith only [mul_le_mul_of_nonneg_right h₂ h₃]

/-- **Summation by parts** (Core, `lem:cut-source-size`): the pairing of a form `B` with a current which on the bonds of `B` is the divergence of `K` plus `p`. -/
theorem norm_pairForm1_divergence_le {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a) {J B p : Form1 N n} {K : Form2 N n} {κ π₀ : ℝ} (hκ : 0 ≤ κ)
    (hJ : ∀ μ x, B μ x ≠ 0 → J μ x = (∑ ν with ν ≠ μ, (a : ℂ)⁻¹ • (K ν μ (x - unit n ν) - K ν μ x)) + p μ x)
    (hK : ∀ μ x, B μ x ≠ 0 → ∀ ν, ν ≠ μ → ‖K ν μ x‖ ≤ κ ∧ ‖K ν μ (x - unit n ν)‖ ≤ κ) (hp : ∀ μ x, B μ x ≠ 0 → ‖p μ x‖ ≤ π₀) :
    ‖ConcretePairing.pairForm1 (a : ℂ) J B‖ ≤ a ^ 4 * (π₀ * formSum B + a⁻¹ * κ * covVariation 1 B) := by
  classical
  have key (μ : Fin 4) : ‖∑ x, ntr (J μ x * B μ x)‖ ≤ π₀ * ∑ x, ‖B μ x‖ + a⁻¹ * κ * ∑ ν with ν ≠ μ, ∑ x, ‖B μ (x + unit n ν) - B μ x‖ := by
    -- the form `K` on the plaquettes at the bonds of `B`
    obtain ⟨K', hK'⟩ : ∃ K' : Fin 4 → Site n → Mat, K' = fun ν x ↦ if B μ x ≠ 0 ∨ B μ (x + unit n ν) ≠ 0 then K ν μ x else 0 := ⟨_, rfl⟩
    have hK'n (ν : Fin 4) (hν : ν ≠ μ) (x : Site n) : ‖K' ν x‖ ≤ κ := by
      rw [hK']
      dsimp only
      split_ifs with h
      · rcases h with h | h
        · exact (hK μ x h ν hν).1
        · have h₁ := (hK μ (x + unit n ν) h ν hν).2
          rwa [add_sub_cancel_right] at h₁
      · rwa [norm_zero]
    have h₁ (x : Site n) : ntr (J μ x * B μ x) = (∑ ν with ν ≠ μ, (a : ℂ)⁻¹ * (ntr (K' ν (x - unit n ν) * B μ x) - ntr (K' ν x * B μ x))) + ntr (p μ x * B μ x) := by
      by_cases hB : B μ x = 0
      · simp only [hB, mul_zero, ntr, Matrix.trace_zero, sub_self, Finset.sum_const_zero, add_zero]
      · have h₂ (ν : Fin 4) : K' ν (x - unit n ν) = K ν μ (x - unit n ν) := by rw [hK']; exact ite_eq_left (Or.inr (by rwa [sub_add_cancel]))
        have h₃ (ν : Fin 4) : K' ν x = K ν μ x := by rw [hK']; exact ite_eq_left (Or.inl hB)
        have h₄ (X Y : Mat) : ntr (X + Y) = ntr X + ntr Y := by rw [ntr, ntr, ntr, Matrix.trace_add, mul_add]
        rw [hJ μ x hB, add_mul, h₄, Finset.sum_mul, ntr_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [h₂, h₃, smul_mul_assoc, ntr_smul, sub_mul, ntr_sub]
    have h₂ : ∑ x, ntr (J μ x * B μ x) = (∑ ν with ν ≠ μ, (a : ℂ)⁻¹ * ∑ x, ntr (K' ν x * (B μ (x + unit n ν) - B μ x))) + ∑ x, ntr (p μ x * B μ x) := by
      rw [Finset.sum_congr rfl fun x _ ↦ h₁ x, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have h₃ : ∑ x, ntr (K' ν (x - unit n ν) * B μ x) = ∑ x, ntr (K' ν x * B μ (x + unit n ν)) := by
        rw [← Equiv.sum_comp (Equiv.addRight (unit n ν)) fun x ↦ ntr (K' ν (x - unit n ν) * B μ x)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Equiv.coe_addRight, add_sub_cancel_right]
      rw [h₃, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_sub, ntr_sub]
    have h₃ : ‖∑ x, ntr (p μ x * B μ x)‖ ≤ π₀ * ∑ x, ‖B μ x‖ := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun x _ ↦ ?_
      by_cases hB : B μ x = 0
      · rw [hB, mul_zero, norm_zero, mul_zero, ntr, Matrix.trace_zero, mul_zero, norm_zero]
      · exact (RetainedNear.norm_ntr_mul_op (p μ x) (B μ x)).trans (mul_le_mul_of_nonneg_right (hp μ x hB) (norm_nonneg _))
    have h₄ : ‖∑ ν with ν ≠ μ, (a : ℂ)⁻¹ * ∑ x, ntr (K' ν x * (B μ (x + unit n ν) - B μ x))‖ ≤ a⁻¹ * κ * ∑ ν with ν ≠ μ, ∑ x, ‖B μ (x + unit n ν) - B μ x‖ := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun ν hν ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ha.le)
      rw [Finset.mul_sum]
      exact norm_sum_le_of_le _ fun x _ ↦ (RetainedNear.norm_ntr_mul_op (K' ν x) _).trans (mul_le_mul_of_nonneg_right (hK'n ν (Finset.mem_filter.1 hν).2 x) (norm_nonneg _))
    rw [h₂]
    exact (norm_add_le _ _).trans (by linarith only [h₃, h₄])
  have h₁ : ConcretePairing.pairForm1 (a : ℂ) J B = (a : ℂ) ^ 4 * ∑ μ, ∑ x, ntr (J μ x * B μ x) := by
    rw [ConcretePairing.pairForm1_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [ConcretePairing.wpair_apply, Finset.mul_sum]
  rw [h₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le_of_le _ fun μ _ ↦ key μ).trans_eq ?_
  unfold formSum covVariation
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Pi.one_apply, Ad_one]

namespace SequenceOperators

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RelativeAverage PairConcrete ConcretePairing

/-- **The datum `μ(c)` of a bond** (Core, the proof of `lem:cut-source-size`: "`R³‖μ‖_∞ ≤ Cr`"), `R = a_c`: if the configuration is `e^{iX}` on the bonds of the two blocks of `c`, with `‖X‖ ≤ rL^{-j}` and differences at most `rL^{-2j}`, and the current is there the divergence of a form `K` plus a form `p`, with `R²‖K‖ ≤ κ` and `R³‖p‖ ≤ κ`, then `R³‖μ(c)‖ ≤ Cκ`. The numbers depend on `N` and `L` only. -/
theorem exists_norm_bondLiftAdjoint_le [NeZero N] {L : ℕ} (hL₃ : 3 ≤ L) : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ {S : SeqDom}, S.L = L → 1 ≤ S.mT → ∀ {G : GaugeGroup N} (hG : G.LieInput) (c : LBond S) (X : Form1 N (SequenceAverages.N0 S)) (U : Config N (SequenceAverages.N0 S)) (J p : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S)) {r κ : ℝ},
    0 ≤ r → r ≤ c₀ → 0 ≤ κ → ‖X‖ ≤ r * (1 / (L : ℝ) ^ c.1.1) → (∀ ν σ z, ‖X ν (z + unit _ σ) - X ν z‖ ≤ r * (1 / (L : ℝ) ^ c.1.1) ^ 2) → (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → U i x = UX X i x) →
    (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → J i x = (∑ ν with ν ≠ i, (aC S)⁻¹ • (K ν i (x - unit _ ν) - K ν i x)) + p i x) →
    (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → ∀ ν, ν ≠ i → c.ac ^ 2 * ‖K ν i x‖ ≤ κ ∧ c.ac ^ 2 * ‖K ν i (x - unit _ ν)‖ ≤ κ) → (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → c.ac ^ 3 * ‖p i x‖ ≤ κ) →
      c.ac ^ 3 * ‖bondLiftAdjoint hG U J c‖ ≤ C₀ * κ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hlift⟩ := exists_compLift_variation_le (N := N) (h := (L - 1) / 2) (by omega)
  refine ⟨min c₁ (1 / 4), 34 * C₁ * N, by positivity, by positivity, fun {S} hSL hmT {G} hG c X U J p K {r κ} hr hrc hκ hX hδ hU hJ hK hp ↦ ?_⟩
  have hh : hS S = (L - 1) / 2 := by rw [hS, hSL]
  have hLh : 2 * ((L - 1) / 2) + 1 = L := by have := L_eq S; rw [hSL, hh] at this; exact this.symm
  have hrc₁ : r ≤ c₁ := hrc.trans (min_le_left _ _)
  have hr₁ : r ≤ 1 / 4 := hrc.trans (min_le_right _ _)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (L : ℝ) ^ c.1.1 := ⟨_, rfl⟩
  have hs₁ : 1 ≤ s := by rw [hs]; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hs₀ : 0 < s := by linarith only [hs₁]
  obtain ⟨Z, hZ⟩ : ∃ Z : Mat, Z = (bondLiftAdjoint hG U J c)ᴴ := ⟨_, rfl⟩
  have hZG : Z ∈ G.lieC := by rw [hZ]; exact G.conjTranspose_mem_lieC (bondLiftAdjoint_mem_lieC hG J c)
  obtain ⟨B, hB⟩ : ∃ B : Form1 N (SequenceAverages.N0 S), B = bondLift S (UX X) c Z := ⟨_, rfl⟩
  have hBU : bondLift S U c Z = B := by rw [hB, bondLift_congr hU]
  have hBc {i : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : B i x ≠ 0) : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 := by
    by_contra hne
    exact hx (by rw [hB]; exact bondLift_apply_eq_zero Z hne)
  have ha := a0_pos S
  have hLr : (S.L : ℝ) = L := by rw [hSL]
  have hac : c.ac = s * a0 S := by rw [LBond.ac, sp, hs, ← hLr]
  have hac₀ : 0 < c.ac := c.ac_pos
  -- the lift
  have hcast : ((2 * hS S + 1 : ℕ) : ℝ) = (L : ℝ) := by rw [← L_eq S, hSL]
  rw [← hh] at hlift
  have hnn (l : ℕ) (hl : l < c.1.1) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
    have h₁ : (2 * hS S + 1) ^ 2 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by have := c.2.1; omega)
    have h₂ : 1 ≤ hS S := by omega
    have h₃ : (2 * hS S + 1) ^ 2 = 4 * (hS S * hS S) + 4 * hS S + 1 := by ring
    have h₄ : hS S ≤ hS S * hS S := Nat.le_mul_of_pos_left _ h₂
    unfold nn
    omega
  have hl := hlift (m := S.mT) (k := S.k) (j := c.1.1) c.2.1 hnn X hr hrc₁ (by rw [hcast]; exact hX) (by rw [hcast]; exact hδ) (bondSingle S c Z)
  rw [hcast, ← hs] at hl
  have hBl : compLift (hS S) S.mT S.k (UX X) c.1.1 (bondSingle S c Z) = B := by rw [hB]; rfl
  rw [hBl] at hl
  have hsingle : formSum (bondSingle S c Z) ≤ ‖Z‖ := by
    unfold formSum
    rw [Finset.sum_eq_single_of_mem c.1.2.2 (Finset.mem_univ _) (fun μ _ hμ ↦ Finset.sum_eq_zero fun x _ ↦ by rw [bondSingle_apply, Pi.single_eq_of_ne hμ, Pi.zero_apply, norm_zero]),
      Finset.sum_eq_single_of_mem (SequenceAverages.crd S c.1.1 c.1.2.1) (Finset.mem_univ _) (fun x _ hx ↦ by rw [bondSingle_apply, Pi.single_eq_same, Pi.single_eq_of_ne hx, norm_zero]), bondSingle_apply, Pi.single_eq_same, Pi.single_eq_same]
  have hl₁ : formSum B ≤ C₁ * s ^ 4 * ‖Z‖ := hl.1.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
  have hl₂ : covVariation (UX X) B ≤ C₁ * s ^ 3 * ‖Z‖ := hl.2.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))
  have hr₂ : r * (1 / s) ≤ 1 / 4 := (mul_le_of_le_one_right hr ((div_le_one hs₀).2 hs₁)).trans hr₁
  have hl₃ : covVariation 1 B ≤ 33 * C₁ * s ^ 3 * ‖Z‖ := by
    have h₁ := covVariation_one_le (V := UX X) (e := 2 * (r * (1 / s))) (fun ν z ↦ norm_UX_sub_one_le (by rw [hs]; exact hX) (by linarith only [hr₂]) ν z) (by linarith only [hr₂]) B
    have h₂ := mul_le_mul_of_nonneg_left hl₁ (by positivity : 0 ≤ 16 * (2 * (r * (1 / s))))
    have h₃ : 16 * (2 * (r * (1 / s))) * (C₁ * s ^ 4 * ‖Z‖) = r * (32 * C₁ * s ^ 3 * ‖Z‖) := by field_simp; ring
    have h₄ : r * (32 * C₁ * s ^ 3 * ‖Z‖) ≤ 1 * (32 * C₁ * s ^ 3 * ‖Z‖) := mul_le_mul_of_nonneg_right (by linarith only [hr₁]) (by positivity)
    linarith only [h₁, h₂, h₃, h₄, hl₂]
  -- the pairing
  have hdiv := norm_pairForm1_divergence_le (a := a0 S) ha (J := J) (B := B) (p := p) (K := K) (κ := κ / c.ac ^ 2) (π₀ := κ / c.ac ^ 3) (by positivity) (fun μ x hx ↦ hJ μ x (hBc hx))
    (fun μ x hx ν hν ↦ ⟨(le_div_iff₀' (by positivity)).2 (hK μ x (hBc hx) ν hν).1, (le_div_iff₀' (by positivity)).2 (hK μ x (hBc hx) ν hν).2⟩) (fun μ x hx ↦ (le_div_iff₀' (by positivity)).2 (hp μ x (hBc hx)))
  have hadj := pairForm1_bondLift hG (U := U) J c hZG
  rw [hBU] at hadj
  have h₁ : ‖pairForm1 (aC S) J B‖ ≤ 34 * C₁ * κ * c.ac * ‖Z‖ := by
    refine hdiv.trans ?_
    have h₂ : κ / c.ac ^ 3 * formSum B ≤ κ / c.ac ^ 3 * (C₁ * s ^ 4 * ‖Z‖) := mul_le_mul_of_nonneg_left hl₁ (by positivity)
    have h₃ : (a0 S)⁻¹ * (κ / c.ac ^ 2) * covVariation 1 B ≤ (a0 S)⁻¹ * (κ / c.ac ^ 2) * (33 * C₁ * s ^ 3 * ‖Z‖) := mul_le_mul_of_nonneg_left hl₃ (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by positivity)).trans_eq ?_
    rw [hac]
    field_simp
    ring
  obtain ⟨μc, hμc⟩ : ∃ μc : Mat, μc = bondLiftAdjoint hG U J c := ⟨_, rfl⟩
  rw [← hμc] at hadj hZ ⊢
  have hZn : ‖Z‖ = ‖μc‖ := by rw [hZ, Matrix.l2_opNorm_conjTranspose]
  have h₂ : ‖μc‖ ^ 2 ≤ N * ‖ntr (μc * Z)‖ := by
    have h₃ := pow_le_pow_left₀ (norm_nonneg μc) (opNorm_le_sqrt_mul_hs μc) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq] at h₃
    refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    rw [ntr_mul_comm, hZ]
    exact Complex.re_le_norm _
  rw [hadj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hZn] at h₁
  rcases (norm_nonneg μc).eq_or_lt with h₃ | h₃
  · rw [← h₃, mul_zero]
    positivity
  · have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ c.ac ^ 4)
    have h₅ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have h₆ : (c.ac * ‖μc‖) * (c.ac ^ 3 * ‖μc‖) ≤ (c.ac * ‖μc‖) * (34 * C₁ * N * κ) := by linarith only [h₄, h₅]
    exact le_of_mul_le_mul_left h₆ (by positivity)

end SequenceOperators

end CoreLean

end

end
