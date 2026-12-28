module

public import CoreLean.WilsonLoop.Core.SplittingPath
public import CoreLean.WilsonLoop.Core.UncutPair
public import CoreLean.AA2a

/-!
# The plaquettes on the path between two splittings

Core, `lem:component-weight`(iv). Let `F` be a gauge field with small plaquettes on a set `W`, and let `A'` be a form with small numbers at `F`. Then the fields `e^{iτa₀A(t)}F` with
the real form `A(t) = A'_R + tA'_I` have small plaquettes in the units of the layers of `W` (`norm_plaq_lineLie_le`). The same holds on the segment between two fields with small
plaquettes (`norm_plaq_segment_le`), without a bound for the derivatives of the form.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies PairConcrete MultiscaleAverages DomainSeq LatticePaths AverageHolo LatticeKappa

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

omit [NeZero N] in
theorem a0_toSeqDom : SequenceAverages.a0 D.toSeqDom = S.spacing 0 := by
  show eta S.L S.k = _
  rw [eta, Scales.spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]

omit [NeZero N] in
/-- The unit of a layer is at most the spacing of the blocks at its points. -/
theorem spacing_le_vectorBlockSpacing {j : ℕ} {x : Site S.size} (hx : x ∈ D.Ω j) : S.spacing j ≤ vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) := by
  have h1 : x.cast D.size_eq_N0 ∈ D.toSeqDom.toDomSeq.Ω j := by
    refine D.toSeqDom.mem_toDomSeq_Ω.2 ?_
    rw [D.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
    exact D.emb_mem_toSeqDom_Ω.2 hx
  refine le_of_eq_of_le ?_ (sp_le_vectorBlockSpacing D.toSeqDom h1)
  rw [S.spacing_eq_pow_mul j, ← a0_toSeqDom D]
  rfl

variable {D} {W : Finset (Site S.size)} {F : GField G S.size} {α : ℝ}

/-- The plaquettes of a field of `plaqFields` in the operator norm. -/
theorem norm_plaq_sub_one_le_of_mem (hα : 0 ≤ α) (hF : SupportField.restrict W F ∈ plaqFields D W α) {j : ℕ} (hj : j ≤ S.k) {μ ν : Fin 4} {x : Site S.size}
    (hx : plaqCorners x μ ν ⊆ W ∩ D.Ω j) : ‖((plaq F.toConfig μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * α * (S.spacing 0 / S.spacing j) ^ 2 := by
  have h1 := plaqDev_extend_le_of_mem_plaqFields D hα hF F hj hx
  rw [SupportField.extend_restrict] at h1
  rw [mul_assoc]
  exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))

/-- A field with small plaquettes in the operator norm is in `plaqFields`. The plaquettes are read at a configuration which is equal to the field on `W`. -/
theorem restrict_mem_plaqFields_of_norm_le {V : Config N S.size} (hV : ∀ b ∈ bondsIn W, (F b.1 b.2 : GLN) = V b.1 b.2)
    (h : ∀ j ≤ S.k, ∀ μ ν x, plaqCorners x μ ν ⊆ W ∩ D.Ω j → ‖((plaq V μ ν x : GLN) : Mat) - 1‖ ≤ α * (S.spacing 0 / S.spacing j) ^ 2) :
    SupportField.restrict W F ∈ plaqFields D W α := fun j hj p hp => by
  obtain ⟨x, μ, ν⟩ := p
  have h1 := (mem_plaquettesIn.1 hp).2
  have h2 : plaqDev ((SupportField.restrict W F).extend 1) (x, μ, ν) = plaqDev F (x, μ, ν) := by
    conv_rhs => rw [← SupportField.extend_restrict (D := W) F]
    exact SupportField.plaqDev_extend_congr 1 F _ (plaquettesIn_mono Finset.inter_subset_left hp)
  rw [h2]
  have h3 : plaqCorners x μ ν ⊆ W := h1.trans Finset.inter_subset_left
  have c1 : x ∈ W := h3 (by simp [plaqCorners])
  have c2 : x + unit _ μ ∈ W := h3 (by simp [plaqCorners])
  have c3 : x + unit _ ν ∈ W := h3 (by simp [plaqCorners])
  have c4 : x + unit _ μ + unit _ ν ∈ W := h3 (by simp [plaqCorners])
  have h4 : plaq F.toConfig μ ν x = plaq V μ ν x := by
    rw [plaq_eq, plaq_eq]
    have e1 : F.toConfig μ x = V μ x := hV (μ, x) (mem_bondsIn.2 ⟨c1, c2⟩)
    have e2 : F.toConfig ν (x + unit _ μ) = V ν (x + unit _ μ) := hV (ν, x + unit _ μ) (mem_bondsIn.2 ⟨c2, c4⟩)
    have e3 : F.toConfig μ (x + unit _ ν) = V μ (x + unit _ ν) := hV (μ, x + unit _ ν) (mem_bondsIn.2 ⟨c3, by rw [add_right_comm]; exact c4⟩)
    have e4 : F.toConfig ν x = V ν x := hV (ν, x) (mem_bondsIn.2 ⟨c1, c3⟩)
    rw [e1, e2, e3, e4]
  refine le_trans ?_ (h j hj μ ν x h1)
  rw [← h4]
  exact hs_le_opNorm (NeZero.pos N) _

/-- **The plaquettes of `e^{iτa₀A(t)}F`** (see the module documentation). -/
theorem norm_plaq_lineLie_le (hα : 0 ≤ α) (hF : SupportField.restrict W F ∈ plaqFields D W α) {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)} {n' : ℝ} (hn' : 0 ≤ n')
    (hA : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q x‖ ≤ n')
    (h1 : Real.sqrt N * α ≤ 1 / 512) (h2 : 3 * n' ≤ 1 / 512) {t : ℂ} (ht : ‖t‖ ≤ 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ S.k) {μ ν : Fin 4} {x : Site S.size}
    (hx : plaqCorners x μ ν ⊆ W ∩ D.Ω j) :
    ‖((plaq (moveC F.toConfig (τ • fun ρ z => PairConcrete.aC D.toSeqDom • lineLie t (A' ρ (z.cast D.size_eq_N0)))) μ ν x : GLN) : Mat) - 1‖ ≤
      (Real.sqrt N * α + 30 * n') * (S.spacing 0 / S.spacing j) ^ 2 := by
  have hη := S.spacing_pos 0
  have hsj := S.spacing_pos j
  have hτn : ∀ Z : Mat, ‖(τ : ℂ) • Z‖ ≤ ‖Z‖ := fun Z => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  have hηj : S.spacing 0 ≤ S.spacing j := by
    rw [S.spacing_eq_pow_mul j]
    exact le_mul_of_one_le_left hη.le (one_le_pow₀ (by exact_mod_cast S.L_pos))
  have ha0 : PairConcrete.aC D.toSeqDom = ((S.spacing 0 : ℝ) : ℂ) := congrArg _ (a0_toSeqDom D)
  -- the numbers of the line at a point
  have hpt : ∀ z ∈ W ∩ D.Ω j, ∀ ρ, S.spacing j * ‖(τ : ℂ) • lineLie t (A' ρ (z.cast D.size_eq_N0))‖ ≤ 1 * (3 * n') := fun z hz ρ => by
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.1 hz
    have a1 := hA _ ⟨z, hz1, rfl⟩
    have a2 := spacing_le_vectorBlockSpacing D hz2
    have a3 : ‖A' ρ (z.cast D.size_eq_N0)‖ ≤ ‖fun μ => A' μ (z.cast D.size_eq_N0)‖ := norm_le_pi_norm (fun μ => A' μ (z.cast D.size_eq_N0)) ρ
    have a4 := mul_le_mul a2 a3 (norm_nonneg _) (vectorBlockSpacing_pos _ _).le
    have a5 : 0 ≤ vectorBlockSpacing D.toSeqDom (z.cast D.size_eq_N0) ^ 2 *
      ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q (z.cast D.size_eq_N0)‖ := by positivity
    have a6 := mul_le_mul_of_nonneg_left ((hτn _).trans (norm_lineLie_le (A' ρ (z.cast D.size_eq_N0)) ht)) hsj.le
    linarith only [a1, a4, a5, a6]
  have hgr : ∀ ρ σ, S.spacing j ^ 2 * ‖MovedPlaquette.Dcov F.toConfig (fun ρ z => (τ : ℂ) • lineLie t (A' ρ (z.cast D.size_eq_N0))) (S.spacing 0) ρ σ x‖ ≤ 1 ^ 2 * (3 * n') := fun ρ σ => by
    have hx0 : x ∈ W ∩ D.Ω j := hx (by simp [plaqCorners])
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.1 hx0
    have a1 := hA _ ⟨x, hz1, rfl⟩
    have a2 := spacing_le_vectorBlockSpacing D hz2
    have e1 : MovedPlaquette.Dcov F.toConfig (fun ρ z => (τ : ℂ) • lineLie t (A' ρ (z.cast D.size_eq_N0))) (S.spacing 0) ρ σ x =
        (τ : ℂ) • lineLie t (Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' (ρ, σ) (x.cast D.size_eq_N0)) := by
      have e2 : Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' (ρ, σ) (x.cast D.size_eq_N0) =
          (((S.spacing 0)⁻¹ : ℝ) : ℂ) • (Ad (F.toConfig ρ x) (A' σ ((x + unit _ ρ).cast D.size_eq_N0)) - A' σ (x.cast D.size_eq_N0)) := by
        change (PairConcrete.aC D.toSeqDom)⁻¹ • (Ad (F.toConfig.cast D.size_eq_N0 ρ (x.cast D.size_eq_N0)) (A' σ (x.cast D.size_eq_N0 + unit _ ρ)) - _) = _
        rw [Config.cast_apply_cast, ha0, ← Complex.ofReal_inv, Site.cast_add_unit]
      rw [e2, lineLie_smul, lineLie_sub, lineLie_Ad t (G.unitary _ (GField.isGField_toConfig F ρ x))]
      unfold MovedPlaquette.Dcov
      beta_reduce
      rw [Ad_smul, ← smul_sub, smul_comm, Complex.ofReal_inv]
    rw [e1]
    have a3 := norm_le_pi_norm (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q (x.cast D.size_eq_N0)) (ρ, σ)
    have a4 := mul_le_mul (pow_le_pow_left₀ hsj.le a2 2) a3 (norm_nonneg _) (by positivity)
    have a5 : 0 ≤ vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖fun μ => A' μ (x.cast D.size_eq_N0)‖ := mul_nonneg (vectorBlockSpacing_pos _ _).le (norm_nonneg _)
    have a6 := mul_le_mul_of_nonneg_left ((hτn _).trans (norm_lineLie_le (Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' (ρ, σ) (x.cast D.size_eq_N0)) ht))
      (sq_nonneg (S.spacing j))
    linarith only [a1, a4, a5, a6]
  have hP : hs (((plaq F.toConfig μ ν x : GLN) : Mat) - 1) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
    have h1 := plaqDev_extend_le_of_mem_plaqFields D hα hF F hj hx
    rwa [SupportField.extend_restrict] at h1
  have h3 := (MovedPlaquette.pair_disc_plaquette G (NeZero.pos N) F.toConfig (GField.isGField_toConfig F) (fun ρ z => (τ : ℂ) • lineLie t (A' ρ (z.cast D.size_eq_N0))) μ ν x hη hηj le_rfl
    (by linarith only [hn'] : 0 ≤ 3 * n') hα hP (hpt _ (hx (by simp [plaqCorners])) μ) (hpt _ (hx (by simp [plaqCorners])) ν) (hpt _ (hx (by simp [plaqCorners])) μ)
    (hpt _ (hx (by simp [plaqCorners])) ν) (hgr μ ν) (hgr ν μ) h1 (by linarith only [h2])).1
  have e3 : moveC F.toConfig (τ • fun ρ z => PairConcrete.aC D.toSeqDom • lineLie t (A' ρ (z.cast D.size_eq_N0))) =
      MovedPlaquette.move F.toConfig (fun ρ z => (τ : ℂ) • lineLie t (A' ρ (z.cast D.size_eq_N0))) (S.spacing 0) := by
    funext ρ z
    change expU (Complex.I • (τ • PairConcrete.aC D.toSeqDom • lineLie t (A' ρ (z.cast D.size_eq_N0)))) * _ = expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • (τ : ℂ) • lineLie t _)) * _
    rw [ha0, ← Complex.coe_smul, smul_comm ((τ : ℝ) : ℂ)]
  rw [e3]
  exact h3.trans_eq (by ring)

/-- **The plaquettes on the segment between two fields with small plaquettes.** -/
theorem norm_plaq_segment_le (hα : 0 ≤ α) (hF : SupportField.restrict W F ∈ plaqFields D W α) {B : Fin 4 → Site S.size → Mat} {m κ : ℝ} (hm : 4 * m ≤ 1) (hm0 : 0 ≤ m)
    {j : ℕ} (hj : j ≤ S.k) (hB : ∀ b ∈ bondsIn W, b.2 ∈ D.Ω j → ‖B b.1 b.2‖ ≤ m * (S.spacing 0 / S.spacing j)) {μ ν : Fin 4} {x : Site S.size}
    (hx : plaqCorners x μ ν ⊆ W ∩ D.Ω j) (hκ : ‖((plaq (moveC F.toConfig B) μ ν x : GLN) : Mat) - 1‖ ≤ κ * (S.spacing 0 / S.spacing j) ^ 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖((plaq (moveC F.toConfig (τ • B)) μ ν x : GLN) : Mat) - 1‖ ≤ (κ + 2 * (Real.sqrt N * α) + 32 * m ^ 2) * (S.spacing 0 / S.spacing j) ^ 2 := by
  have h0 := norm_plaq_sub_one_le_of_mem hα hF hj hx
  set l := S.spacing 0 / S.spacing j with hl
  have hl0 : 0 ≤ l := (div_pos (S.spacing_pos 0) (S.spacing_pos j)).le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (S.spacing_pos j), S.spacing_eq_pow_mul j]
    exact le_mul_of_one_le_left (S.spacing_pos 0).le (one_le_pow₀ (by exact_mod_cast S.L_pos))
  have c : ∀ z ∈ plaqCorners x μ ν, z ∈ W ∧ z ∈ D.Ω j := fun z hz => Finset.mem_inter.1 (hx hz)
  have c1 := c x (by simp [plaqCorners])
  have c2 := c (x + unit _ μ) (by simp [plaqCorners])
  have c3 := c (x + unit _ ν) (by simp [plaqCorners])
  have c4 := c (x + unit _ μ + unit _ ν) (by simp [plaqCorners])
  have hκ' : ‖((plaq (moveC F.toConfig B) μ ν x : GLN) : Mat) - ((plaq F.toConfig μ ν x : GLN) : Mat)‖ ≤ (κ + Real.sqrt N * α) * l ^ 2 := by
    have e1 : ((plaq (moveC F.toConfig B) μ ν x : GLN) : Mat) - ((plaq F.toConfig μ ν x : GLN) : Mat) =
      (((plaq (moveC F.toConfig B) μ ν x : GLN) : Mat) - 1) - (((plaq F.toConfig μ ν x : GLN) : Mat) - 1) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans ((add_le_add hκ h0).trans_eq (by ring))
  have h1 := norm_plaq_moveC_smul_le (GField.isGField_toConfig F) B μ ν x (m := m * l) (hB (μ, x) (mem_bondsIn.2 ⟨c1.1, c2.1⟩) c1.2)
    (hB (ν, x + unit _ μ) (mem_bondsIn.2 ⟨c2.1, c4.1⟩) c2.2) (hB (μ, x + unit _ ν) (mem_bondsIn.2 ⟨c3.1, by rw [add_right_comm]; exact c4.1⟩) c3.2)
    (hB (ν, x) (mem_bondsIn.2 ⟨c1.1, c3.1⟩) c1.2) (by linarith only [hm, mul_le_of_le_one_right hm0 hl1]) hκ' hτ
  have e2 : ((plaq (moveC F.toConfig (τ • B)) μ ν x : GLN) : Mat) - 1 =
    (((plaq (moveC F.toConfig (τ • B)) μ ν x : GLN) : Mat) - ((plaq F.toConfig μ ν x : GLN) : Mat)) + (((plaq F.toConfig μ ν x : GLN) : Mat) - 1) := by abel
  rw [e2]
  exact (norm_add_le _ _).trans ((add_le_add h1 h0).trans_eq (by ring))

omit [NeZero N] in
/-- **The plaquettes of two configurations which are transforms of each other on a set** by a gauge transformation with values in `G`. -/
theorem norm_plaq_sub_one_eq_of_transform {n : ℕ} [NeZero n] {W : Finset (Site n)} {V V' : Config N n} (s : Site n → G.carrier)
    (h : ∀ b ∈ bondsIn W, V' b.1 b.2 = (s b.2 : GLN) * V b.1 b.2 * (s (b.2 + unit _ b.1) : GLN)⁻¹) {μ ν : Fin 4} {x : Site n} (hx : plaqCorners x μ ν ⊆ W) :
    ‖((plaq V' μ ν x : GLN) : Mat) - 1‖ = ‖((plaq V μ ν x : GLN) : Mat) - 1‖ := by
  have c1 : x ∈ W := hx (by simp [plaqCorners])
  have c2 : x + unit _ μ ∈ W := hx (by simp [plaqCorners])
  have c3 : x + unit _ ν ∈ W := hx (by simp [plaqCorners])
  have c4 : x + unit _ μ + unit _ ν ∈ W := hx (by simp [plaqCorners])
  have hcom : x + unit _ ν + unit _ μ = x + unit _ μ + unit _ ν := add_right_comm _ _ _
  have q1 : V' μ x = _ := h (μ, x) (mem_bondsIn.2 ⟨c1, c2⟩)
  have q2 : V' ν (x + unit _ μ) = _ := h (ν, x + unit _ μ) (mem_bondsIn.2 ⟨c2, c4⟩)
  have q3 : V' μ (x + unit _ ν) = (s (x + unit _ ν) : GLN) * V μ (x + unit _ ν) * (s (x + unit _ μ + unit _ ν) : GLN)⁻¹ := by
    rw [← hcom]
    exact h (μ, x + unit _ ν) (mem_bondsIn.2 ⟨c3, hcom.symm ▸ c4⟩)
  have q4 : V' ν x = _ := h (ν, x) (mem_bondsIn.2 ⟨c1, c3⟩)
  have e : plaq V' μ ν x = (s x : GLN) * plaq V μ ν x * (s x : GLN)⁻¹ := by
    rw [plaq_eq, plaq_eq, q1, q2, q3, q4]
    group
  have e2 : (((s x : GLN) * plaq V μ ν x * (s x : GLN)⁻¹ : GLN) : Mat) - 1 = Ad (s x : GLN) (((plaq V μ ν x : GLN) : Mat) - 1) := by
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, e2, GaugeGroup.opNorm_Ad (s x).2]

omit [NeZero N] in
/-- The configuration `e^{iB}F` at a bond. -/
theorem moveC_toConfig_apply (F : GField G S.size) (B : Fin 4 → Site S.size → Mat) (b : Fin 4 × Site S.size) :
    moveC F.toConfig B b.1 b.2 = expU (Complex.I • B b.1 b.2) * (F b.1 b.2 : GLN) := rfl

omit [NeZero N] in
/-- The configuration `e^{iτB}F` at a bond. -/
theorem moveC_smul_apply (F : GField G S.size) (τ : ℝ) (B : Fin 4 → Site S.size → Mat) (b : Fin 4 × Site S.size) :
    moveC F.toConfig (τ • B) b.1 b.2 = expU (Complex.I • τ • B b.1 b.2) * (F b.1 b.2 : GLN) := by
  unfold moveC
  rw [Pi.smul_apply, Pi.smul_apply]
  rfl

/-- **The fields `e^{iτa₀A(t)}F` have small plaquettes.** -/
theorem mem_plaqFields_lineLie (hα : 0 ≤ α) (hF : SupportField.restrict W F ∈ plaqFields D W α) {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)} {n' : ℝ} (hn' : 0 ≤ n')
    (hA : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q x‖ ≤ n')
    (h1 : Real.sqrt N * α ≤ 1 / 512) (h2 : 3 * n' ≤ 1 / 512) {c : ℝ} (hc : Real.sqrt N * α + 30 * n' ≤ c) {t : ℂ} (ht : ‖t‖ ≤ 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {F₁ : GField G S.size} (hF₁ : ∀ b ∈ bondsIn W, (F₁ b.1 b.2 : GLN) =
      expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • lineLie t (A' b.1 (b.2.cast D.size_eq_N0))) * (F b.1 b.2 : GLN)) :
    SupportField.restrict W F₁ ∈ plaqFields D W c := by
  refine restrict_mem_plaqFields_of_norm_le (V := moveC F.toConfig (τ • fun ρ z => PairConcrete.aC D.toSeqDom • lineLie t (A' ρ (z.cast D.size_eq_N0)))) (fun b hb => ?_) fun j hj μ ν x hx => ?_
  · rw [moveC_smul_apply]
    exact hF₁ b hb
  · have a1 := norm_plaq_lineLie_le (t := t) hα hF hn' hA h1 h2 ht hτ hj hx
    exact le_trans a1 (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- **The fields `e^{iτB}F'` have small plaquettes** if `e^{iB}F'` is a transform of `e^{ia₀A(t)}F` on `W`, and `B` is small. -/
theorem mem_plaqFields_segment (hα : 0 ≤ α) {F' : GField G S.size} (hF : SupportField.restrict W F ∈ plaqFields D W α) (hF' : SupportField.restrict W F' ∈ plaqFields D W α)
    {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)} {n' : ℝ} (hn' : 0 ≤ n')
    (hA : ∀ x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)), vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q x‖ ≤ n')
    (h1 : Real.sqrt N * α ≤ 1 / 512) (h2 : 3 * n' ≤ 1 / 512) {t : ℂ} (ht : ‖t‖ ≤ 2) (s : Site S.size → G.carrier) {B : Fin 4 → Site S.size → Mat} {m : ℝ} (hm0 : 0 ≤ m) (hm : 4 * m ≤ 1)
    (hB : ∀ j, ∀ b ∈ bondsIn W, b.2 ∈ D.Ω j → ‖B b.1 b.2‖ ≤ m * (S.spacing 0 / S.spacing j))
    (hs : ∀ b ∈ bondsIn W, expU (Complex.I • B b.1 b.2) * (F' b.1 b.2 : GLN) =
      (s b.2 : GLN) * (expU (Complex.I • PairConcrete.aC D.toSeqDom • lineLie t (A' b.1 (b.2.cast D.size_eq_N0))) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹)
    {c : ℝ} (hc : 3 * (Real.sqrt N * α) + 30 * n' + 32 * m ^ 2 ≤ c) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {F₁ : GField G S.size}
    (hF₁ : ∀ b ∈ bondsIn W, (F₁ b.1 b.2 : GLN) = expU (Complex.I • τ • B b.1 b.2) * (F' b.1 b.2 : GLN)) : SupportField.restrict W F₁ ∈ plaqFields D W c := by
  refine restrict_mem_plaqFields_of_norm_le (V := moveC F'.toConfig (τ • B)) (fun b hb => ?_) fun j hj μ ν x hx => ?_
  · rw [moveC_smul_apply]
    exact hF₁ b hb
  · have a1 := norm_plaq_lineLie_le (t := t) hα hF hn' hA h1 h2 ht (right_mem_Icc.2 zero_le_one) hj hx
    rw [one_smul] at a1
    have hs' : ∀ b ∈ bondsIn W, moveC F'.toConfig B b.1 b.2 =
        (s b.2 : GLN) * moveC F.toConfig (fun ρ z => PairConcrete.aC D.toSeqDom • lineLie t (A' ρ (z.cast D.size_eq_N0))) b.1 b.2 * (s (b.2 + unit _ b.1) : GLN)⁻¹ := fun b hb => by
      rw [moveC_toConfig_apply, moveC_toConfig_apply]
      exact hs b hb
    have a2 := norm_plaq_sub_one_eq_of_transform s hs' (hx.trans Finset.inter_subset_left)
    rw [← a2] at a1
    have a3 := norm_plaq_segment_le hα hF' hm hm0 hj (hB j) hx a1 hτ
    exact le_trans a3 (mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _))

end WilsonLoop

end CoreLean

end
