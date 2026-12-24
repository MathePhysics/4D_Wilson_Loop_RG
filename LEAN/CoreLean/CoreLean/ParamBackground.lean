module

public import CoreLean.ParamTripleInst
public import CoreLean.BlockInverseSpacing
public import CoreLean.MovedPlaquette
public import CoreLean.LB1
public import CoreLean.CubeField7
public import CoreLean.LocalUnitsField
public import CoreLean.ShortestPaths
public import CoreLean.VW1a
public import CoreLean.LocalUnitsProof
public import CoreLean.VW3b2

@[expose] public section

/-!
# `prop:parameter-field`: the background of the triple on `Z̃(σ)`

BALABAN_CORE.tex, proof of `prop:parameter-field`, "The triple", the paragraph after `B_s`: a point `x` of `Z̃(σ)`
lies within `4a_{j(x)+1}` of `□̃⁴` for a cube `□ ∈ 𝒟_j` with `□̃⁹ ⊆ Y(σ)`; the points of `□̃⁹` have the scales `j - 1`,
`j`, `j + 1`, so `C_x` lies in `□̃⁵ ⊆ □̃⁹`, where the quadruple has the representation of `𝔔_X(□, 0)`; the plaquettes
of its gauge field are at most `10α(a₀/a_j)²` (`cor:moved-plaquette`) and the complex part is bounded in the unit `a_j`.
* `scale_of_enl`, `scale_le_succ_of_not_mem`, `cube_in_enl5`, `norm_inv_a0_smul`, `plaq_U0_le`, `background_on_cube`, `triple_background`,
  `transport_moved_le`, `window_transport`, `window_cube`, `window_holder_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators LatticePaths
  BlockHolonomies

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The scales of the points of `□̃^r`** are `j - 1`, `j`, `j + 1` for `□ ∈ 𝒟_j`, if `(r + 2)L ≤ R` and
`r + 4 ≤ R`. -/
lemma scale_of_enl {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {r : ℕ}
    (hR1 : (r + 2) * S.L ≤ S.R) (hR2 : r + 4 ≤ S.R) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q r) :
    (q.1 : ℕ) - 1 ≤ S.toDomSeq.sc x ∧ S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0]; exact Nat.zero_le _
    · have hR' : (((r : ℝ) + 1) + 1) * S.L ≤ (S.R : ℝ) := by
        have : (((r + 2) * S.L : ℕ) : ℝ) ≤ (S.R : ℝ) := by exact_mod_cast hR1
        push_cast at this; linarith
      have hmem := near_mem_prev_gen (ρ := (r : ℝ) + 1) hR'
        (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 hx'
      exact (S.toDomSeq.mem_iff x _).1 (S.mem_toDomSeq_Ω.2 hmem)
  · by_contra hn
    push Not at hn
    have hmem := (S.toDomSeq.mem_iff x ((q.1 : ℕ) + 2)).2 (by omega)
    have hR4 : (r : ℝ) + 4 ≤ (S.R : ℝ) := by
      have : ((r + 4 : ℕ) : ℝ) ≤ (S.R : ℝ) := by exact_mod_cast hR2
      push_cast at this; linarith
    exact not_mem_Ω2_of_enl hD hq (K := r) hR4 (CoreLean.WalkFamilies.enl_mono q (Nat.le_succ r) hx) (S.mem_toDomSeq_Ω.1 hmem)

omit hD in
/-- A torus point outside `Ω_{j+2}` has a scale at most `j + 1`. -/
lemma scale_le_succ_of_not_mem {y : Tor (ellT S.L S.mT)} {j : ℕ} (h : y ∉ S.Ω (j + 2)) :
    (S.toContSeq).D.scale y ≤ j + 1 := by
  by_contra hc
  push Not at hc
  have hm := ((S.toContSeq).D.mem_scale y).1
  have h2 : y ∈ (S.toContSeq).D.Ω (j + 2) := (S.toContSeq).D.Ω_anti (by omega) hm
  exact h (by rw [← S.toContSeq_Ω]; exact h2)

omit hD in
lemma sp_succ_succ (j : ℕ) : sp S.L S.k (j + 2) = (S.L : ℝ) ^ 2 * sp S.L S.k j := by
  unfold sp; ring

omit hD in
lemma sp_le_of_le {i j : ℕ} (h : i ≤ j) : sp S.L S.k i ≤ sp S.L S.k j := by
  unfold sp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) h)
    (eta_pos (k := S.k) S.Lpos).le

/-- **The cubes `C_x` of the points of `Z̃(σ)` lie in `□̃⁵`** (core, proof of `prop:parameter-field`, "The triple"): for
`z = ef w`, `w ∈ □̃⁴`, `dist(x, z) ≤ 4a_{j(z)+1}` and `dist(y, x) ≤ 8a_{j(x)+1}`, `y` lies within `6M_wa_j` of the
centre of `□`, if `12L² ≤ M_w`. -/
lemma cube_in_enl5 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) {w : Site (SequenceAverages.N0 S)} (hw : w ∈ enl q 4)
    {x : Tor (ellT S.L S.mT)} (hx : dist x (S.ef w) ≤ 4 * sp S.L S.k ((S.toContSeq).D.scale (S.ef w) + 1))
    {y : Tor (ellT S.L S.mT)} (hy : dist y x ≤ 8 * sp S.L S.k ((S.toContSeq).D.scale x + 1)) :
    dist y (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1 := by
  have hL3 := S.three_le_L
  have hsp0 : 0 ≤ sp S.L S.k q.1 := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
  have hsM : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
  have hw' : dist (S.ef w) (cubeC hM hR (q := q)) ≤ ((4 : ℕ) + 1 : ℝ) * sM S q.1 := hw
  -- the scale of `w`
  have hsw := (scale_of_enl hD hq (r := 4) (by omega) (by omega) hw).2
  rw [SeqDom.sc_eq] at hsw
  have h1 : sp S.L S.k ((S.toContSeq).D.scale (S.ef w) + 1) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
    rw [← sp_succ_succ]; exact sp_le_of_le (by omega)
  have hk : 12 * ((S.L : ℝ) ^ 2 * sp S.L S.k q.1) ≤ sM S q.1 := by
    rw [hsM, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h12 hsp0
  have hB0 : 0 ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := mul_nonneg (by positivity) hsp0
  push_cast at hw'
  -- `x` lies within `6M_wa_j` of the centre, so its scale is at most `j + 1`
  have hx5 : dist x (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 + 4 * ((S.L : ℝ) ^ 2 * sp S.L S.k q.1) := by
    have := dist_triangle x (S.ef w) (cubeC hM hR (q := q))
    linarith only [this, hx, hw', h1]
  have hx6 : dist x (cubeC hM hR (q := q)) ≤ 6 * sM S q.1 := by linarith only [hx5, hk, hB0]
  have hR8 : (6 : ℝ) + 2 ≤ S.R := by
    have h1' : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR'
    have h2' : (3 : ℝ) ≤ S.L := by exact_mod_cast hL3
    linarith only [h1', h2']
  have hxs : (S.toContSeq).D.scale x ≤ q.1 + 1 := scale_le_succ_of_not_mem
    (near_not_mem_succ2_gen (ρ := 6) hR8 (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) hx6)
  have h2 : sp S.L S.k ((S.toContSeq).D.scale x + 1) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
    rw [← sp_succ_succ]; exact sp_le_of_le (by omega)
  have hyx := dist_triangle y x (cubeC hM hR (q := q))
  push_cast
  linarith only [hyx, hx5, hy, h2, hk, hB0]

omit hD in
/-- `‖(a₀)⁻¹X‖ = a₀⁻¹‖X‖`. -/
lemma norm_inv_a0_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖((SequenceAverages.a0 S : ℂ))⁻¹ • X‖ = (SequenceAverages.a0 S)⁻¹ * ‖X‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]

omit hD in
/-- **The plaquettes of the gauge field of a small representation** (`cor:moved-plaquette` at the trivial gauge field,
then the covariance of the plaquettes): if `U₀^v = e^{iA}` on the bonds of `Q` with `a_j‖A‖ ≤ α`,
`a_j²‖∇A‖ ≤ α` in the unit `a_j = L^ja₀`, `α ≤ 1/512`, a plaquette with its corners in `Q` has
`|U₀(∂p) - 1| ≤ 10α(a₀/a_j)²`. -/
lemma plaq_U0_le {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hS : RetainedUnit.SmallWith G S j Q U0 B α α₁) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 512) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (h1 : x ∈ Q) (h2 : x + unit _ μ ∈ Q) (h3 : x + unit _ ν ∈ Q)
    (h4 : x + unit _ μ + unit _ ν ∈ Q) :
    hs (((plaq U0 μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      10 * α * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2 := by
  obtain ⟨A, v, hv, -, -, hgauge, hsmall, hdiff⟩ := hS
  have ha0 := SequenceAverages.a0_pos S
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * SequenceAverages.a0 S := rfl
  have hspa : sp S.L S.k j * (SequenceAverages.a0 S)⁻¹ = (S.L : ℝ) ^ j := by
    rw [hsp, mul_assoc, mul_inv_cancel₀ ha0.ne', mul_one]
  have h4' : x + unit _ ν + unit _ μ ∈ Q := by rwa [add_right_comm]
  let A' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ :=
    fun ρ z => ((SequenceAverages.a0 S : ℂ))⁻¹ • A ρ z
  -- on the bonds of `Q`, the gauge transform of `U₀` is the move of the trivial gauge field by `A'`
  have hb : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q →
      U0.gauge v ρ z = MovedPlaquette.move (1 : Config N (SequenceAverages.N0 S)) A' (SequenceAverages.a0 S) ρ z :=
    fun ρ z hz hz' => by
      rw [hgauge ρ z hz hz']
      simp only [MovedPlaquette.move, A', smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha0.ne'), one_smul,
        Pi.one_apply, mul_one]
  have hP : plaq (U0.gauge v) μ ν x =
      plaq (MovedPlaquette.move (1 : Config N (SequenceAverages.N0 S)) A' (SequenceAverages.a0 S)) μ ν x := by
    rw [plaq_eq, plaq_eq, hb μ x h1 h2, hb ν (x + unit _ μ) h2 h4, hb μ (x + unit _ ν) h3 h4', hb ν x h1 h3]
  -- the bounds of `A'` in the unit `a_j`
  have hA : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q → sp S.L S.k j * ‖A' ρ z‖ ≤ α := fun ρ z hz hz' => by
    show sp S.L S.k j * ‖((SequenceAverages.a0 S : ℂ))⁻¹ • A ρ z‖ ≤ α
    rw [norm_inv_a0_smul, ← mul_assoc, hspa]
    exact (hsmall ρ z hz hz').1
  have hD : ∀ μ' ν', x + unit _ μ' ∈ Q → x + unit _ ν' ∈ Q → x + unit _ μ' + unit _ ν' ∈ Q →
      sp S.L S.k j ^ 2 * ‖MovedPlaquette.Dcov (1 : Config N (SequenceAverages.N0 S)) A' (SequenceAverages.a0 S) μ' ν' x‖
        ≤ α := fun μ' ν' hμ' hν' hμν' => by
    have hd := (hdiff ν' μ' ν' x h1 hν' hν' hμ' hμν').1
    have hn : ‖MovedPlaquette.Dcov (1 : Config N (SequenceAverages.N0 S)) A' (SequenceAverages.a0 S) μ' ν' x‖ =
        (SequenceAverages.a0 S)⁻¹ ^ 2 * ‖A ν' (x + unit _ μ') - A ν' x‖ := by
      simp only [MovedPlaquette.Dcov, A', Pi.one_apply, Ad_one, ← smul_sub, norm_inv_a0_smul]
      ring
    rw [hn, ← mul_assoc, ← mul_pow, hspa]
    have h0 : 0 ≤ (S.L : ℝ) ^ j * ‖A ν' x‖ := mul_nonneg (by positivity) (norm_nonneg _)
    linarith only [hd, h0]
  have hplaq1 : ((plaq (1 : Config N (SequenceAverages.N0 S)) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) = 1 := by simp [plaq_eq]
  have hP0 : hs (((plaq (1 : Config N (SequenceAverages.N0 S)) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 0 * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2 := by
    rw [hplaq1, sub_self, zero_mul]; simp [hs, hs2, ntr]
  have hmov := (MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
    (1 : Config N (SequenceAverages.N0 S)) (fun _ _ => G.carrier.one_mem) A' μ ν x ha0
    (by rw [hsp]; exact le_mul_of_one_le_left ha0.le (one_le_pow₀ (by exact_mod_cast S.Lpos))) le_rfl hα0
    hP0 (hA μ x h1 h2) (hA ν (x + unit _ μ) h2 h4) (hA μ (x + unit _ ν) h3 h4') (hA ν x h1 h3)
    (hD μ ν h2 h3 h4) (hD ν μ h3 h2 h4') (by simp) hα)
  rw [hplaq1] at hmov
  -- the covariance of the plaquettes
  have hcov : plaq U0 μ ν x = (v x)⁻¹ * plaq (U0.gauge v) μ ν x * v x := by
    rw [plaq_gauge]; group
  rw [hcov, BlockHolonomies.hs_conj_sub_one (G.unitary _ (hv x)), hP]
  exact hmov.1.trans hmov.2

/-- **The background on a cube inside `□̃⁹`** (core, proof of `prop:parameter-field`, "The triple"): if the
configuration is `e^{iB}U₀` on the bonds of `□̃⁹` with `U₀^v = e^{iA}`, `a_j‖A‖, a_j²‖∇A‖ ≤ α`,
`a_j‖B‖ + a_j²‖∇_{U₀}B‖ ≤ α₁` (`𝔔_X(□, 0)`, unit `a_j`, `α, α₁ ≤ c ≤ 1/512`), then on a set `C ⊆ □̃⁵` the gauge field
`U₀` and the complex part `B` satisfy the local conditions of `RetainedTripleSetBackground` with `ε_p = 10L²c` and
`L²c`: the points of `□̃⁹` have scales at most `j + 1`, so the units `a_{j(z)}` are at most `La_j`. -/
lemma background_on_cube {N : ℕ} [NeZero N] {G : GaugeGroup N} {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {V : Config N (SequenceAverages.N0 S)}
    {α α₁ c : ℝ} (hα0 : 0 ≤ α) (hαc : α ≤ c) (hα₁c : α₁ ≤ c) (hc : c ≤ 1 / 512)
    (hsm : smallCfg G q.1 (enl q 9) V α α₁) {C : Set (Site (SequenceAverages.N0 S))} (hC : C ⊆ enl q 5)
    (trivial : Prop) (htriv : ¬ trivial) :
    ∃ (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)),
      (∀ i z, z ∈ bondsOf C i → U i z ∈ G.carrier ∧ X i z ∈ G.lieC ∧ V i z = AverageHolo.moveC U X i z) ∧
      (trivial → ∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z ∈ C, u z ∈ G.carrier) ∧
        ∀ i z, z ∈ bondsOf C i → U i z = (RelativeAverage.oneC (N := N)).gauge u i z) ∧
      (∀ j ≤ S.k, PlaqBoundHS U (C ∩ S.toDomSeq.Ω j)
        ((10 * (S.L : ℝ) ^ 2 * c) * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2)) ∧
      (∀ i z, z ∈ bondsOf C i → (S.L : ℝ) ^ (S.toDomSeq.sc z) * ‖X i z‖ ≤ (S.L : ℝ) ^ 2 * c) ∧
      ∀ i j z, PlaqIn C j i z →
        (S.L : ℝ) ^ (S.toDomSeq.sc z) * ‖X i z‖ +
          ((S.L : ℝ) ^ (S.toDomSeq.sc z)) ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ (S.L : ℝ) ^ 2 * c := by
  obtain ⟨U0, B, hV, hS⟩ := hsm
  have hS' := hS
  obtain ⟨A, v, hv, hAl, hBl, hgauge, hsmall, hdiff⟩ := hS'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h59 : enl q 5 ⊆ enl q 9 := CoreLean.WalkFamilies.enl_mono q (by norm_num)
  have hCQ : ∀ z ∈ C, z ∈ enl q 9 := fun z hz => h59 (hC hz)
  -- the scales of the points of `C`
  have hsc : ∀ z ∈ C, S.toDomSeq.sc z ≤ q.1 + 1 := fun z hz =>
    (scale_of_enl hD hq (r := 5) (by omega) (by have := S.three_le_L; omega) (hC hz)).2
  have hpow : ∀ z ∈ C, (S.L : ℝ) ^ (S.toDomSeq.sc z) ≤ S.L * (S.L : ℝ) ^ (q.1 : ℕ) := fun z hz => by
    calc (S.L : ℝ) ^ (S.toDomSeq.sc z) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 (hsc z hz)
      _ = S.L * (S.L : ℝ) ^ (q.1 : ℕ) := by ring
  have hLc : c ≤ (S.L : ℝ) ^ 2 * c := le_mul_of_one_le_left (hα0.trans hαc) (one_le_pow₀ hL1)
  refine ⟨U0, B, fun i z hz => ⟨?_, hBl i z, hV i z (hCQ z hz.1) (hCQ _ hz.2)⟩, fun h => absurd h htriv,
    fun j _ μ ν z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_⟩
  · -- `U₀ = v⁻¹ e^{iA} v` on the bonds of `□̃⁹`
    have hg := hgauge i z (hCQ z hz.1) (hCQ _ hz.2)
    have e : U0 i z = (v z)⁻¹ * expU (Complex.I • A i z) * v (z + unit _ i) := by
      rw [← hg]; simp only [Config.gauge]; group
    rw [e]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv z)) (RelativeAverage.exp_mem_of_lie G (hAl i z))) (hv _)
  · -- the plaquettes, in the units of the scales of their corners
    obtain ⟨⟨hz1, hzj⟩, ⟨hz2, -⟩, ⟨hz3, -⟩, ⟨hz4, -⟩⟩ := hz
    have hjz : j ≤ S.toDomSeq.sc z := (S.toDomSeq.mem_iff z j).1 hzj
    have hj : j ≤ (q.1 : ℕ) + 1 := hjz.trans (hsc z hz1)
    have ha0 := SequenceAverages.a0_pos S
    have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hspq := Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)
    -- `(a₀/a_{j(□)})² ≤ L²(a₀/a_j)²` for `j ≤ j(□) + 1`
    have hratio : (SequenceAverages.a0 S / sp S.L S.k (q.1 : ℕ)) ^ 2 ≤
        (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2 := by
      have hs1 : sp S.L S.k j ≤ S.L * sp S.L S.k (q.1 : ℕ) := by
        calc sp S.L S.k j ≤ sp S.L S.k ((q.1 : ℕ) + 1) := sp_le_of_le hj
          _ = S.L * sp S.L S.k (q.1 : ℕ) := by unfold sp; ring
      rw [← mul_pow]
      refine pow_le_pow_left₀ (div_nonneg ha0.le hspq.le) ?_ 2
      rw [mul_div_assoc', le_div_iff₀ hspj, div_mul_eq_mul_div, div_le_iff₀ hspq]
      nlinarith only [hs1, ha0, hL1]
    have hb : hs (((plaq U0 μ ν z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        10 * α * (SequenceAverages.a0 S / sp S.L S.k (q.1 : ℕ)) ^ 2 := by
      exact plaq_U0_le hS hα0 (hαc.trans hc) (hCQ z hz1) (hCQ _ hz2) (hCQ _ hz3) (hCQ _ hz4)
    calc _ ≤ 10 * α * (SequenceAverages.a0 S / sp S.L S.k (q.1 : ℕ)) ^ 2 := hb
      _ ≤ 10 * c * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) :=
        mul_le_mul (by linarith only [hαc]) hratio (sq_nonneg _) (by linarith only [hα0, hαc])
      _ = _ := by ring
  · -- the complex part, at a bond
    obtain ⟨-, hB⟩ := hsmall i z (hCQ z hz.1) (hCQ _ hz.2)
    calc (S.L : ℝ) ^ (S.toDomSeq.sc z) * ‖B i z‖ ≤ S.L * (S.L : ℝ) ^ (q.1 : ℕ) * ‖B i z‖ :=
          mul_le_mul_of_nonneg_right (hpow z hz.1) (norm_nonneg _)
      _ = S.L * ((S.L : ℝ) ^ (q.1 : ℕ) * ‖B i z‖) := by ring
      _ ≤ S.L * c := mul_le_mul_of_nonneg_left (hB.trans hα₁c) (by positivity)
      _ ≤ (S.L : ℝ) ^ 2 * c := by
        have : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith only [hL1]
        exact mul_le_mul_of_nonneg_right this (hα0.trans hαc)
  · -- the complex part and its covariant differences, at a plaquette
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
    obtain ⟨-, hd⟩ := hdiff i j i z (hCQ z hz1) (hCQ _ hz3) (hCQ _ hz3) (hCQ _ hz2) (hCQ _ hz4)
    set a := (S.L : ℝ) ^ (S.toDomSeq.sc z)
    set b := (S.L : ℝ) ^ (q.1 : ℕ)
    have ha : a ≤ S.L * b := hpow z hz1
    have ha0 : 0 ≤ a := by positivity
    have hn1 := norm_nonneg (B i z)
    have hn2 := norm_nonneg (Ad (U0 j z) (B i (z + unit _ j)) - B i z)
    have hb0 : 0 ≤ b := by positivity
    have h1 : a * ‖B i z‖ ≤ (S.L : ℝ) ^ 2 * (b * ‖B i z‖) := by
      have : a ≤ (S.L : ℝ) ^ 2 * b := ha.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hL1]) hb0)
      nlinarith only [this, hn1]
    have h2 : a ^ 2 * ‖Ad (U0 j z) (B i (z + unit _ j)) - B i z‖ ≤
        (S.L : ℝ) ^ 2 * (b ^ 2 * ‖Ad (U0 j z) (B i (z + unit _ j)) - B i z‖) := by
      have : a ^ 2 ≤ (S.L : ℝ) ^ 2 * b ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ha0 ha 2
      nlinarith only [this, hn2]
    have h3 : (S.L : ℝ) ^ 2 * (b * ‖B i z‖ + b ^ 2 * ‖Ad (U0 j z) (B i (z + unit _ j)) - B i z‖) ≤
        (S.L : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_left (hd.trans hα₁c) (by positivity)
    linarith only [h1, h2, h3]

/-- **The background of the triple on `Z̃(σ)`** (core, proof of `prop:parameter-field`, "The triple"): at a quadruple
admissible for `𝔔_X` on `Y(σ)`, every point `x` of the enlargement of `Z(σ)` lies near `□̃⁴` of a cube `□ ∈ 𝒟` with
`□̃⁹ ⊆ Y(σ)`; the quadruple lies in `𝔔_X(□, 0) ⊆ 𝔔_v^γ(□)`, so its configuration is small on `□̃⁹` with
`α + α₁ < c_cube`, and `C_x ⊆ □̃⁵` (`cube_in_enl5`); `background_on_cube` gives the local representation on `C_x`. -/
theorem triple_background {N : ℕ} [NeZero N] {G : GaugeGroup N} {RW : ℕ} (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {ccube cE γ β : ℝ} {RX : ℕ} (hc : ccube ≤ 1 / 512) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    (trivial : Prop) (htriv : ¬ trivial) :
    RetainedTripleSetBackground (G := G) (ZSigma hD m n Yc σ) Φ.U (10 * (S.L : ℝ) ^ 2 * ccube)
      ((S.L : ℝ) ^ 2 * ccube) trivial := by
  intro x hx
  obtain ⟨z, ⟨q, hq, hY, w, hw, rfl⟩, hxz⟩ := hx
  have hQ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hY)
  obtain ⟨-, hv⟩ := hQ
  simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
  obtain ⟨⟨α, α₁, hα0, hα₁0, hlt, hsm⟩, -⟩ := hv
  exact background_on_cube hD hq hα0 (by linarith only [hα₁0, hlt]) (by linarith only [hα0, hlt]) hc hsm
    (fun y hy => cube_in_enl5 hD hq hR' h12 hw hxz hy) trivial htriv

omit hD in
/-- **The transports of a moved configuration along a path in `R`** (as `pair_transport_le`, for a configuration
which is `e^{iB}U₀` on the bonds of `R` with `U₀` in `G` there and `‖B‖ ≤ ε`): `‖Ad_{V(γ)}Z‖ ≤ e^{2ε|γ|}‖Z‖`. -/
theorem transport_moved_le {N : ℕ} [NeZero N] {G : GaugeGroup N} {R : Set (Site (SequenceAverages.N0 S))}
    {V U0 : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ z, z ∈ R → z + unit _ μ ∈ R → U0 μ z ∈ G.carrier)
    (hV : ∀ μ z, z ∈ R → z + unit _ μ ∈ R → V μ z = AverageHolo.moveC U0 B μ z) {ε : ℝ}
    (hB : ∀ μ z, z ∈ R → z + unit _ μ ∈ R → ‖B μ z‖ ≤ ε) :
    ∀ (γ : List (Bond (SequenceAverages.N0 S))), (∀ b ∈ γ, b.site ∈ R ∧ b.plus ∈ R) →
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V.hol γ) Z‖ ≤ Real.exp (2 * ε) ^ γ.length * ‖Z‖
  | [], _, Z => by simp [Config.hol, Ad]
  | b :: γ, hγ, Z => by
    have ih := transport_moved_le hU hV hB γ (fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb')) Z
    have hbond : ∀ (κ : Fin 4) (y : Site (SequenceAverages.N0 S)), y ∈ R → y + unit _ κ ∈ R →
        ‖((V κ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Real.exp ε ∧
          ‖(((V κ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Real.exp ε := fun κ y h1 h2 => by
      rw [hV κ y h1 h2]
      obtain ⟨k1, k2⟩ := bond_norm_le (G.unitary _ (hU κ y h1 h2)) (B κ y)
      exact ⟨k1.trans (Real.exp_le_exp.2 (hB κ y h1 h2)), k2.trans (Real.exp_le_exp.2 (hB κ y h1 h2))⟩
    have hval : ‖((V.val b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Real.exp ε ∧
        ‖(((V.val b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Real.exp ε := by
      obtain ⟨hs, hp⟩ := hγ b List.mem_cons_self
      obtain ⟨y, κ, s⟩ := b
      cases s
      · have hpl : Bond.plus ⟨y, κ, false⟩ = y - unit _ κ := by simp [Bond.plus]
        rw [hpl] at hp
        have hy : y - unit _ κ + unit _ κ = y := sub_add_cancel _ _
        have hv : V.val ⟨y, κ, false⟩ = (V κ (y - unit _ κ))⁻¹ := by simp [Config.val]
        obtain ⟨k1, k2⟩ := hbond κ (y - unit _ κ) hp (by rw [hy]; exact hs)
        rw [hv, inv_inv]
        exact ⟨k2, k1⟩
      · have hpl : Bond.plus ⟨y, κ, true⟩ = y + unit _ κ := by simp [Bond.plus]
        rw [hpl] at hp
        have hv : V.val ⟨y, κ, true⟩ = V κ y := by simp [Config.val]
        rw [hv]
        exact hbond κ y hs hp
    rw [Transports.hol_cons, Ad_mul, List.length_cons, pow_succ]
    set W := V.val b
    set Y := Ad (V.hol γ) Z
    have hAd : ‖Ad W Y‖ ≤ ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ * ‖Y‖ *
        ‖(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hexp : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [← Real.exp_add]; ring_nf
    have hY0 := norm_nonneg Y
    have hW0 := norm_nonneg ((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
    have hpow : 0 ≤ Real.exp (2 * ε) ^ γ.length := pow_nonneg (Real.exp_pos _).le _
    calc ‖Ad W Y‖ ≤ ‖((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ * ‖Y‖ *
          ‖(((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ)‖ := hAd
      _ ≤ Real.exp ε * (Real.exp (2 * ε) ^ γ.length * ‖Z‖) * Real.exp ε := by
          gcongr
          · exact hval.1
          · exact hval.2
      _ = Real.exp (2 * ε) ^ γ.length * Real.exp (2 * ε) * ‖Z‖ := by rw [hexp]; ring

/-- **The transports in the windows of `Z(σ)`** (the constant `Γ` of (T3)): at a quadruple admissible for `𝔔_X` on
`Y(σ)`, for a point `y` of `Z(σ)` and a shortest path `γ` between two points of its window `Δ̃(y)`,
`‖Ad_{𝐔(γ)}Z‖ ≤ e^{16Lc}‖Z‖`: `y` lies in `□̃⁴` of a cube with `□̃⁹ ⊆ Y(σ)`; `γ` runs within `L^{j(y)} ≤ L^{j+1}` fine
steps of `y` (`shortest_in_cube`), hence in `□̃⁵`, where `𝐔 = e^{iB}U₀`, `a_j‖B‖ ≤ c`, and `|γ| ≤ 8L^{j+1}`. -/
theorem window_transport {N : ℕ} [NeZero N] {G : GaugeGroup N} {RW : ℕ}
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) {m n : ℕ}
    {Yc σ : Set (Tor (ellT S.L S.mT))} {ccube cE γ β : ℝ} {RX : ℕ} (hc0 : 0 ≤ ccube) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    (y : Bp S) (hy : y.1 ∈ S.ef ⁻¹' ZSigma hD m n Yc σ) (x x' : Site (SequenceAverages.N0 S))
    (path : List (Bond (SequenceAverages.N0 S))) (hx : x ∈ blockTilde y) (hx' : x' ∈ blockTilde y)
    (hp : Transports.IsShortest x x' path) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad (Φ.U.hol path) Z‖ ≤ Real.exp (16 * S.L * ccube) * ‖Z‖ := by
  obtain ⟨q, hq, hY, w, hw, hwe⟩ := hy
  have hyw : y.1 = w := (Lattices.emb_injective S.Lpos (SequenceAverages.N0_eq S) : Function.Injective S.ef) hwe.symm
  rw [← hyw] at hw
  obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hY)
  simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
  obtain ⟨⟨α, α₁, hα0, hα₁0, hlt, U0, B, hV, A, v, hvG, hAl, -, hgauge, hsmall, -⟩, -⟩ := hv
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 := S.three_le_L
  set r := S.L ^ S.toDomSeq.sc y.1 with hr
  -- the scale of `y` and the window
  have hsc : S.toDomSeq.sc y.1 ≤ q.1 + 1 :=
    (scale_of_enl hD hq (r := 4) (by omega) (by omega) hw).2
  have hrx : Blocks.dinf x y.1 ≤ r := (show Blocks.dinf x y.1 < r from hx).le
  have hrx' : Blocks.dinf x' y.1 ≤ r := (show Blocks.dinf x' y.1 < r from hx').le
  have hd1 : Blocks.d1 x x' ≤ 8 * r := by
    have h1 := d1_le_four_dinf' x x'
    have h2 := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at h2
    omega
  have hrk : r ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le _)
  have hN : 20 * S.L ^ S.k < SequenceAverages.N0 S := by
    have hN0 := SequenceAverages.N0_eq S
    have hpos : 0 < S.L ^ S.k := pow_pos S.Lpos _
    have : 20 * S.L ^ S.k < 2 * (S.L ^ S.mT * S.L ^ S.k) := by nlinarith only [h10, hpos]
    rw [hN0, pow_add]; exact this
  have hn : 2 * (2 * r + Blocks.d1 x x') < SequenceAverages.N0 S := by omega
  have hpath := Transports.shortest_in_cube hp hrx hrx' hn
  -- the points within `r` fine steps of `y` lie in `□̃⁵ ⊆ □̃⁹`
  have hR9 : ∀ z, Blocks.dinf z y.1 ≤ r → z ∈ enl q 9 := fun z hz => by
    have hsp0 := (Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)).le
    have hdz : dist (S.ef z) (S.ef y.1) ≤ (S.L : ℝ) * sp S.L S.k q.1 := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have h1 : (Blocks.dinf z y.1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
        calc (Blocks.dinf z y.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hz
          _ = (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by rw [hr]; push_cast; ring
          _ ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hsc
      calc (Blocks.dinf z y.1 : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k :=
            mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le
        _ = (S.L : ℝ) * sp S.L S.k q.1 := by unfold sp; ring
    have hw' : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ ((4 : ℕ) + 1 : ℝ) * sM S q.1 := hw
    have hsM : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
    have hLs : (S.L : ℝ) * sp S.L S.k q.1 ≤ sM S q.1 := by
      rw [hsM]
      refine mul_le_mul_of_nonneg_right ?_ hsp0
      nlinarith only [h12, hL1]
    have hzc : dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q.1 := by
      have := dist_triangle (S.ef z) (S.ef y.1) (cubeC hM hR (q := q))
      push_cast at hw' ⊢
      have hsM0 : 0 ≤ sM S q.1 := by rw [hsM]; positivity
      linarith only [this, hdz, hw', hLs, hsM0]
    exact hzc
  have hR : ∀ b ∈ path, b.site ∈ {z | Blocks.dinf z y.1 ≤ r} ∧ b.plus ∈ {z | Blocks.dinf z y.1 ≤ r} :=
    fun b hb => hpath b hb
  -- the transport bound
  have hU0 : ∀ μ z, z ∈ {z | Blocks.dinf z y.1 ≤ r} → z + unit _ μ ∈ {z | Blocks.dinf z y.1 ≤ r} →
      U0 μ z ∈ G.carrier := fun μ z h1 h2 => by
    have hg := hgauge μ z (hR9 z h1) (hR9 _ h2)
    have e : U0 μ z = (v z)⁻¹ * expU (Complex.I • A μ z) * v (z + unit _ μ) := by
      rw [← hg]; simp only [Config.gauge]; group
    rw [e]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hvG z)) (RelativeAverage.exp_mem_of_lie G (hAl μ z)))
      (hvG _)
  have hLq : (0 : ℝ) < (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  have hBe : ∀ μ z, z ∈ {z | Blocks.dinf z y.1 ≤ r} → z + unit _ μ ∈ {z | Blocks.dinf z y.1 ≤ r} →
      ‖B μ z‖ ≤ ccube / (S.L : ℝ) ^ (q.1 : ℕ) := fun μ z h1 h2 => by
    rw [le_div_iff₀ hLq, mul_comm]
    exact (hsmall μ z (hR9 z h1) (hR9 _ h2)).2.trans (by linarith only [hα0, hlt])
  have ht := transport_moved_le hU0 (fun μ z h1 h2 => hV μ z (hR9 z h1) (hR9 _ h2)) hBe path hR Z
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hlen : (path.length : ℝ) ≤ 8 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
    rw [hp.2.2]
    calc (Blocks.d1 x x' : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hd1
      _ = 8 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by rw [hr]; push_cast; ring
      _ ≤ 8 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by gcongr
  have e : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) = S.L * (S.L : ℝ) ^ (q.1 : ℕ) := by ring
  rw [e] at hlen
  have hcq : 0 ≤ ccube / (S.L : ℝ) ^ (q.1 : ℕ) := div_nonneg hc0 hLq.le
  calc (path.length : ℝ) * (2 * (ccube / (S.L : ℝ) ^ (q.1 : ℕ)))
      ≤ 8 * (S.L * (S.L : ℝ) ^ (q.1 : ℕ)) * (2 * (ccube / (S.L : ℝ) ^ (q.1 : ℕ))) :=
        mul_le_mul_of_nonneg_right hlen (by linarith only [hcq])
    _ = 16 * S.L * ccube := by field_simp; ring

/-- **The windows which meet `Z̃(σ)`** (for the data of the triple): if a point `z₀` of the window of `y ∈ 𝐁` lies in
the enlargement of `Z(σ)`, there is a cube `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ)` such that `j(y) ≤ j(□) + 2` (the separation of
the domain sequence: `z₀ ∉ Ω_{j(□)+2}`) and the window of `y` lies in `□̃⁵`, if `12L² ≤ M_w`. -/
lemma window_cube {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))} (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) {z₀ : Site (SequenceAverages.N0 S)}
    (hz₀ : S.ef z₀ ∈ retainedTripleSetEnlargement (ZSigma hD m n Yc σ))
    (hyz : Blocks.dinf y.1 z₀ < S.L ^ S.toDomSeq.sc y.1) :
    ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ enl q 9 ⊆ YSigma (S := S) m n Yc σ ∧
      S.toDomSeq.sc y.1 ≤ q.1 + 2 ∧
      ∀ z, Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1 → z ∈ enl q 5 := by
  obtain ⟨_, ⟨q, hq, hY, w, hw, rfl⟩, hxz⟩ := hz₀
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 := S.three_le_L
  have hsp0 : 0 ≤ sp S.L S.k q.1 := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
  have hsM : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
  have hk : 12 * ((S.L : ℝ) ^ 2 * sp S.L S.k q.1) ≤ sM S q.1 := by
    rw [hsM, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h12 hsp0
  have hB0 : 0 ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := mul_nonneg (by positivity) hsp0
  have hw' : dist (S.ef w) (cubeC hM hR (q := q)) ≤ ((4 : ℕ) + 1 : ℝ) * sM S q.1 := hw
  push_cast at hw'
  have hsw := (scale_of_enl hD hq (r := 4) (by omega) (by omega) hw).2
  rw [SeqDom.sc_eq] at hsw
  have h1 : sp S.L S.k ((S.toContSeq).D.scale (S.ef w) + 1) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
    rw [← sp_succ_succ]; exact sp_le_of_le (by omega)
  -- `z₀` within `5M_wa_j + 4L²a_j` of the centre, so outside `Ω_{j+2}`
  have hz5 : dist (S.ef z₀) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 + 4 * ((S.L : ℝ) ^ 2 * sp S.L S.k q.1) := by
    have := dist_triangle (S.ef z₀) (S.ef w) (cubeC hM hR (q := q))
    linarith only [this, hxz, hw', h1]
  have hR8 : (6 : ℝ) + 2 ≤ S.R := by
    have h1' : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR'
    have h2' : (3 : ℝ) ≤ S.L := by exact_mod_cast hL3
    linarith only [h1', h2']
  have hz6 : dist (S.ef z₀) (cubeC hM hR (q := q)) ≤ 6 * sM S q.1 := by linarith only [hz5, hk, hB0]
  have hz₀n : S.ef z₀ ∉ S.Ω (q.1 + 2) :=
    near_not_mem_succ2_gen (ρ := 6) hR8 (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) hz6
  -- `j(y) ≤ j(□) + 2`, by the separation of the domain sequence
  have hdy : dist (S.ef y.1) (S.ef z₀) < sp S.L S.k (S.toDomSeq.sc y.1) := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    unfold sp
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hyz) (eta_pos (k := S.k) S.Lpos)
  have hsy : S.toDomSeq.sc y.1 ≤ q.1 + 2 := by
    by_contra hc
    push Not at hc
    set j := S.toDomSeq.sc y.1
    have hjk : j ≤ S.k := S.toDomSeq.sc_le _
    have hyΩ : S.ef y.1 ∈ S.Ω (j - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega), ← S.toContSeq_Ω]
      have hj' : j = (S.toContSeq).D.scale (S.ef y.1) := SeqDom.sc_eq S y.1
      rw [hj']
      exact ((S.toContSeq).D.mem_scale _).1
    have hz₀c : S.ef z₀ ∈ (S.Ω (j - 1))ᶜ := fun h => hz₀n (S.Ω_anti (by omega) h)
    have hsep := S.sep (j - 1) (by omega) (by omega) ⟨_, hz₀c⟩ ⟨_, hyΩ⟩
    have hle := setDist_le hz₀c hyΩ
    have hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have : S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
      exact_mod_cast this
    have hspj : sp S.L S.k j = S.L * sp S.L S.k (j - 1) := by
      have : j = j - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [this]
      unfold sp; ring
    have hsp1 := (Lattices.sp_pos (k := S.k) S.Lpos (j - 1)).le
    rw [dist_comm] at hdy
    have : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) ≥ S.L * sp S.L S.k (j - 1) :=
      mul_le_mul_of_nonneg_right hRM hsp1
    linarith only [hsep, hle, hdy, hspj, this]
  -- the window lies in `□̃⁵`
  refine ⟨q, hq, hY, hsy, fun z hz => ?_⟩
  have h2 : sp S.L S.k (S.toDomSeq.sc y.1) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
    rw [← sp_succ_succ]; exact sp_le_of_le hsy
  have hzy : dist (S.ef z) (S.ef y.1) < sp S.L S.k (S.toDomSeq.sc y.1) := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    unfold sp
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hz) (eta_pos (k := S.k) S.Lpos)
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
  have t1 := dist_triangle (S.ef z) (S.ef y.1) (cubeC hM hR (q := q))
  have t2 := dist_triangle (S.ef y.1) (S.ef z₀) (cubeC hM hR (q := q))
  push_cast
  linarith only [t1, t2, hzy, hdy, hz5, h2, hk, hB0]

/-- **The weighted Hölder norm of a family on one window** (F594): for a window of a point `y` of scale
`j ≤ j(□) + 2` inside `□̃⁵`, on whose sites the family is bounded by `M_sup` and whose short pairs (at most
`L^{j(□)}` apart, paths in `□̃⁹`) have Hölder quotients at scale `j(□)` at most `M_hold`, with transports at most `2`
along the shortest paths of the window: `a_j²(v + m) ≤ L⁴a_{j(□)}²(M_sup + L^{2β}(M_hold + 3M_sup))`. -/
lemma window_holder_le {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] (V : Config N (SequenceAverages.N0 S))
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (Y : Set (Tor (ellT S.L S.mT))) (y : Bp S) (q : ℕ) (hj : S.toDomSeq.sc y.1 ≤ q + 2)
    (P : ι → Site (SequenceAverages.N0 S) → Prop) (X : Set (Site (SequenceAverages.N0 S)))
    (hwin : ∀ i z, Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1 → P i z)
    (hpath : ∀ (x x' : Site (SequenceAverages.N0 S)) γ, Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 → Transports.IsShortest x x' γ → pathIn X γ ∧
        ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖)
    {Msup Mhold : ℝ} (hMs : ∀ i z, P i z → ‖f i z‖ ≤ Msup)
    (hMh : ∀ a ∈ holdIdx q P X, holdTerm q V β f a ≤ Mhold) (hMs0 : 0 ≤ Msup) (hMh0 : 0 ≤ Mhold) :
    let j := S.toDomSeq.sc y.val
    let C : Set (Site (SequenceAverages.N0 S)) := {z | S.ef z ∈ Y ∧ Blocks.dinf y.val z < S.L ^ j}
    let v := sSup {t | ∃ i x, x ∈ C ∧ t = ‖f i x‖}
    let m := sSup {t | ∃ i x x' path, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ j ∧ Transports.IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (V.hol path) (f i x') - f i x‖}
    (SequenceAverages.a0 S * aB S y) ^ (-(-2 : ℝ)) * (v + m) ≤
      (S.L : ℝ) ^ 4 * sp S.L S.k q ^ 2 * (Msup + (S.L : ℝ) ^ (2 * β) * (Mhold + 3 * Msup)) := by
  intro j C v m
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := by linarith only [hL1]
  have hLβ : (1 : ℝ) ≤ (S.L : ℝ) ^ (2 * β) := Real.one_le_rpow hL1 (by linarith only [hβ])
  -- the value part
  have hv : v ≤ Msup := Real.sSup_le (by rintro _ ⟨i, x, hx, rfl⟩; exact hMs i x (hwin i x hx.2)) hMs0
  -- the ratio of the units of the scales `j` and `j(□)`
  have hjq : ∀ d : ℝ, 0 < d → (d / (S.L : ℝ) ^ j) ^ (-β) ≤ (S.L : ℝ) ^ (2 * β) * (d / (S.L : ℝ) ^ q) ^ (-β) := by
    intro d hd
    have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
    have hLq : (0 : ℝ) < (S.L : ℝ) ^ q := by positivity
    have e : (d / (S.L : ℝ) ^ j) = (d / (S.L : ℝ) ^ q) * ((S.L : ℝ) ^ q / (S.L : ℝ) ^ j) := by
      field_simp
    rw [e, Real.mul_rpow (div_pos hd hLq).le (div_pos hLq hLj).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_pos hd hLq).le _)
    rw [Real.rpow_neg (div_pos hLq hLj).le, ← Real.inv_rpow (div_pos hLq hLj).le, inv_div]
    have hr : (S.L : ℝ) ^ j / (S.L : ℝ) ^ q ≤ (S.L : ℝ) ^ (2 : ℝ) := by
      rw [div_le_iff₀ hLq, Real.rpow_two, ← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc ((S.L : ℝ) ^ j / (S.L : ℝ) ^ q) ^ β ≤ ((S.L : ℝ) ^ (2 : ℝ)) ^ β :=
          Real.rpow_le_rpow (div_pos hLj hLq).le hr hβ
      _ = (S.L : ℝ) ^ (2 * β) := by rw [← Real.rpow_mul hLpos.le]
  -- the Hölder part
  have hm : m ≤ (S.L : ℝ) ^ (2 * β) * (Mhold + 3 * Msup) := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, x, x', path, hx, hx', hne, hd, hsh, rfl⟩
    have hd0 : (0 : ℝ) < Blocks.d1 x x' := by
      have : 0 < Blocks.d1 x x' := by
        by_contra h0
        push Not at h0
        exact hne (Transports.eq_of_d1_eq_zero (by omega))
      exact_mod_cast this
    obtain ⟨hpi, htr⟩ := hpath x x' path hx.2 hx'.2 hsh
    have hq := hjq _ hd0
    by_cases hshort : Blocks.d1 x x' ≤ S.L ^ q
    · -- a short pair is a pair of the modulus of the cube
      have ha : (i, x, x', path) ∈ holdIdx q P X :=
        ⟨hwin i x hx.2, hwin i x' hx'.2, hne, hshort, hsh, hpi⟩
      have hT := hMh _ ha
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (V.hol path) (f i x') - f i x‖
          ≤ (S.L : ℝ) ^ (2 * β) * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ q) ^ (-β) *
              ‖Ad (V.hol path) (f i x') - f i x‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
        _ = (S.L : ℝ) ^ (2 * β) * holdTerm q V β f (i, x, x', path) := by unfold holdTerm; ring
        _ ≤ (S.L : ℝ) ^ (2 * β) * (Mhold + 3 * Msup) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith only [hT, hMs0]
    · -- a long pair: the difference is at most three times the supremum
      push Not at hshort
      have hlong : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ q) ^ (-β) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith only [hβ])
        rw [le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hshort.le
      have hdiff : ‖Ad (V.hol path) (f i x') - f i x‖ ≤ 3 * Msup := by
        have h1 := htr (f i x')
        have h2 := hMs i x' (hwin i x' hx'.2)
        have h3 := hMs i x (hwin i x hx.2)
        calc ‖Ad (V.hol path) (f i x') - f i x‖ ≤ ‖Ad (V.hol path) (f i x')‖ + ‖f i x‖ := norm_sub_le _ _
          _ ≤ 3 * Msup := by linarith only [h1, h2, h3]
      have hpos : 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) :=
        Real.rpow_nonneg (div_nonneg hd0.le (by positivity)) _
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (V.hol path) (f i x') - f i x‖
          ≤ (S.L : ℝ) ^ (2 * β) * 1 * (3 * Msup) := by
            refine mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left hlong (by positivity))) hdiff
              (norm_nonneg _) (by positivity)
        _ ≤ (S.L : ℝ) ^ (2 * β) * (Mhold + 3 * Msup) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (by linarith only [hMh0]) (by positivity)
  -- the unit `a_j ≤ L²a_{j(□)}`
  have hunit : (SequenceAverages.a0 S * aB S y) ^ (-(-2 : ℝ)) ≤ (S.L : ℝ) ^ 4 * sp S.L S.k q ^ 2 := by
    rw [neg_neg, Real.rpow_two]
    have hsp : SequenceAverages.a0 S * aB S y ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q := by
      have : SequenceAverages.a0 S * aB S y = sp S.L S.k (S.toDomSeq.sc y.1) := by
        unfold aB sp; ring
      rw [this, ← sp_succ_succ]
      exact sp_le_of_le hj
    have h0 : 0 ≤ SequenceAverages.a0 S * aB S y := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
    calc (SequenceAverages.a0 S * aB S y) ^ 2 ≤ ((S.L : ℝ) ^ 2 * sp S.L S.k q) ^ 2 :=
          pow_le_pow_left₀ h0 hsp 2
      _ = (S.L : ℝ) ^ 4 * sp S.L S.k q ^ 2 := by ring
  have hvm0 : 0 ≤ v + m := add_nonneg (Real.sSup_nonneg (by rintro _ ⟨i, x, -, rfl⟩; exact norm_nonneg _))
    (Real.sSup_nonneg (by
      rintro _ ⟨i, x, x', path, -, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _) (norm_nonneg _)))
  calc (SequenceAverages.a0 S * aB S y) ^ (-(-2 : ℝ)) * (v + m)
      ≤ (S.L : ℝ) ^ 4 * sp S.L S.k q ^ 2 * (v + m) := mul_le_mul_of_nonneg_right hunit hvm0
    _ ≤ (S.L : ℝ) ^ 4 * sp S.L S.k q ^ 2 * (Msup + (S.L : ℝ) ^ (2 * β) * (Mhold + 3 * Msup)) :=
        mul_le_mul_of_nonneg_left (add_le_add hv hm) (by positivity)

omit hD in
/-- A neighbour of a site of `□̃^r` lies in `□̃^{r+1}`. -/
lemma enl_add_unit {q : Cube S hM hR} {r : ℕ} {z : Site (SequenceAverages.N0 S)} (hz : z ∈ enl q r) (μ : Fin 4) :
    z + unit _ μ ∈ enl q (r + 1) := by
  have hz' : dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((r : ℕ) + 1 : ℝ) * sM S q.1 := hz
  show dist (S.ef (z + unit _ μ)) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  have h1 := dist_ef_add_unit z μ
  have h2 := dist_triangle (S.ef (z + unit _ μ)) (S.ef z) (cubeC hM hR (q := q))
  have hsp : SequenceAverages.a0 S ≤ sp S.L S.k q.1 := by
    have : SequenceAverages.a0 S = sp S.L S.k 0 := by unfold sp; simp [SequenceAverages.a0]
    rw [this]; exact sp_le_of_le (Nat.zero_le _)
  have hsM : sp S.L S.k q.1 ≤ sM S q.1 := by
    have e : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
    rw [e]
    have h1' : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h0 := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
    nlinarith only [h1', h0]
  push_cast at hz' ⊢
  linarith only [h1, h2, hz', hsp, hsM]

/-- **The transports in a window at scale `j(□) + 2`** (F594): at a quadruple admissible for `𝔔_X` on `Y(σ)`, for a
cube with `□̃⁹ ⊆ Y(σ)`, a point `y` of `□̃⁵` of scale at most `j(□) + 2`, and a shortest path between two points of
its window: the path runs in `□̃⁹`, and `‖Ad_{𝐔(γ)}Z‖ ≤ e^{16L²c}‖Z‖` (`|γ| ≤ 8L^{j+2}`, `a_j‖B‖ ≤ c`). -/
theorem window_transport2 {N : ℕ} [NeZero N] {G : GaugeGroup N} {RW : ℕ}
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) {m n : ℕ}
    {Yc σ : Set (Tor (ellT S.L S.mT))} {ccube cE γ β : ℝ} {RX : ℕ} (hc0 : 0 ≤ ccube) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hY : enl q 9 ⊆ YSigma (S := S) m n Yc σ)
    (y : Bp S) (hy5 : y.1 ∈ enl q 5) (hsy : S.toDomSeq.sc y.1 ≤ q.1 + 2) (x x' : Site (SequenceAverages.N0 S))
    (path : List (Bond (SequenceAverages.N0 S))) (hx : Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1)
    (hx' : Blocks.dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1) (hp : Transports.IsShortest x x' path) :
    pathIn (enl q 9) path ∧
      ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (Φ.U.hol path) Z‖ ≤ Real.exp (16 * (S.L : ℝ) ^ 2 * ccube) * ‖Z‖ := by
  obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hY)
  simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
  obtain ⟨⟨α, α₁, hα0, hα₁0, hlt, U0, B, hV, A, v, hvG, hAl, -, hgauge, hsmall, -⟩, -⟩ := hv
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set r := S.L ^ S.toDomSeq.sc y.1 with hr
  have hrx : Blocks.dinf x y.1 ≤ r := by rw [Blocks.dinf_comm]; exact hx.le
  have hrx' : Blocks.dinf x' y.1 ≤ r := by rw [Blocks.dinf_comm]; exact hx'.le
  have hd1 : Blocks.d1 x x' ≤ 8 * r := by
    have h1 := d1_le_four_dinf' x x'
    have h2 := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at h2
    omega
  have hrk : r ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le _)
  have hN : 20 * S.L ^ S.k < SequenceAverages.N0 S := by
    have hN0 := SequenceAverages.N0_eq S
    have hpos : 0 < S.L ^ S.k := pow_pos S.Lpos _
    have : 20 * S.L ^ S.k < 2 * (S.L ^ S.mT * S.L ^ S.k) := by nlinarith only [h10, hpos]
    rw [hN0, pow_add]; exact this
  have hn : 2 * (2 * r + Blocks.d1 x x') < SequenceAverages.N0 S := by omega
  have hpath := Transports.shortest_in_cube hp hrx hrx' hn
  have hsp0 := (Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)).le
  have hsM : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
  -- the points within `r` fine steps of `y` lie in `□̃⁹`
  have hR9 : ∀ z, Blocks.dinf z y.1 ≤ r → z ∈ enl q 9 := fun z hz => by
    have hdz : dist (S.ef z) (S.ef y.1) ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have h1 : (Blocks.dinf z y.1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
        calc (Blocks.dinf z y.1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hz
          _ = (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by rw [hr]; push_cast; ring
          _ ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := pow_le_pow_right₀ hL1 hsy
      calc (Blocks.dinf z y.1 : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * eta S.L S.k :=
            mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le
        _ = (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := by unfold sp; ring
    have hw' : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1 := hy5
    have hLs : 12 * ((S.L : ℝ) ^ 2 * sp S.L S.k q.1) ≤ sM S q.1 := by
      rw [hsM, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h12 hsp0
    have hB0 : 0 ≤ (S.L : ℝ) ^ 2 * sp S.L S.k q.1 := mul_nonneg (by positivity) hsp0
    show dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q.1
    have := dist_triangle (S.ef z) (S.ef y.1) (cubeC hM hR (q := q))
    push_cast at hw' ⊢
    linarith only [this, hdz, hw', hLs, hB0]
  have hR : ∀ b ∈ path, b.site ∈ {z | Blocks.dinf z y.1 ≤ r} ∧ b.plus ∈ {z | Blocks.dinf z y.1 ≤ r} :=
    fun b hb => hpath b hb
  refine ⟨fun b hb => ⟨hR9 _ (hR b hb).1, hR9 _ (hR b hb).2⟩, fun Z => ?_⟩
  have hU0 : ∀ μ z, z ∈ {z | Blocks.dinf z y.1 ≤ r} → z + unit _ μ ∈ {z | Blocks.dinf z y.1 ≤ r} →
      U0 μ z ∈ G.carrier := fun μ z h1 h2 => by
    have hg := hgauge μ z (hR9 z h1) (hR9 _ h2)
    have e : U0 μ z = (v z)⁻¹ * expU (Complex.I • A μ z) * v (z + unit _ μ) := by
      rw [← hg]; simp only [Config.gauge]; group
    rw [e]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hvG z)) (RelativeAverage.exp_mem_of_lie G (hAl μ z)))
      (hvG _)
  have hLq : (0 : ℝ) < (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  have hBe : ∀ μ z, z ∈ {z | Blocks.dinf z y.1 ≤ r} → z + unit _ μ ∈ {z | Blocks.dinf z y.1 ≤ r} →
      ‖B μ z‖ ≤ ccube / (S.L : ℝ) ^ (q.1 : ℕ) := fun μ z h1 h2 => by
    rw [le_div_iff₀ hLq, mul_comm]
    exact (hsmall μ z (hR9 z h1) (hR9 _ h2)).2.trans (by linarith only [hα0, hlt])
  have ht := transport_moved_le hU0 (fun μ z h1 h2 => hV μ z (hR9 z h1) (hR9 _ h2)) hBe path hR Z
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hlen : (path.length : ℝ) ≤ 8 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
    rw [hp.2.2]
    calc (Blocks.d1 x x' : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast hd1
      _ = 8 * (S.L : ℝ) ^ (S.toDomSeq.sc y.1) := by rw [hr]; push_cast; ring
      _ ≤ 8 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by gcongr
  have e : (S.L : ℝ) ^ ((q.1 : ℕ) + 2) = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ) := by ring
  rw [e] at hlen
  have hcq : 0 ≤ ccube / (S.L : ℝ) ^ (q.1 : ℕ) := div_nonneg hc0 hLq.le
  calc (path.length : ℝ) * (2 * (ccube / (S.L : ℝ) ^ (q.1 : ℕ)))
      ≤ 8 * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ)) * (2 * (ccube / (S.L : ℝ) ^ (q.1 : ℕ))) :=
        mul_le_mul_of_nonneg_right hlen (by linarith only [hcq])
    _ = 16 * (S.L : ℝ) ^ 2 * ccube := by field_simp; ring

/-- A point of the enlargement of `Z(σ)` lies in `□̃⁵` of a cube `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ)`. -/
lemma enlargement_cube {m n : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))} (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ retainedTripleSetEnlargement (ZSigma hD m n Yc σ)) :
    ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ enl q 9 ⊆ YSigma (S := S) m n Yc σ ∧
      x ∈ enl q 5 := by
  obtain ⟨_, ⟨q, hq, hY, w, hw, rfl⟩, hxz⟩ := hx
  have h0 : dist (S.ef x) (S.ef x) ≤ 8 * sp S.L S.k ((S.toContSeq).D.scale (S.ef x) + 1) := by
    rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := S.k) S.Lpos _).le
  exact ⟨q, hq, hY, cube_in_enl5 hD hq hR' h12 hw hxz h0⟩

/-- `e^{16L²c} ≤ 2` if `32L²c ≤ 1`. -/
lemma exp_transport_le_two {c : ℝ} (hc : 32 * (S.L : ℝ) ^ 2 * c ≤ 1) : Real.exp (16 * (S.L : ℝ) ^ 2 * c) ≤ 2 := by
  have h1 : Real.exp (16 * (S.L : ℝ) ^ 2 * c) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith only [hc])
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (1 / 2)
  have h5 : Real.exp (1 / 2) ≤ 2 := by nlinarith only [h2, h3, h4]
  exact h1.trans h5

/-- **The Hölder parts of the data of the triple** (core, proof of `prop:parameter-field`, "The triple", (b);
F594): a family which, for every cube `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ)`, is defined on the places `P_□` of `□̃⁹` (which
contain those of `□̃⁵`) with `a_{j(□)}²‖f‖_{∞,P_□} ≤ γ` and `a_{j(□)}²[f]_{β;P_□} ≤ γ`, has the Hölder norm of the
triple on the enlargement of `Z(σ)` at most `5L⁴L^{2β}γ`: every window which meets it is a window of a point of scale
at most `j(□) + 2` in `□̃⁵` (`window_cube`), with transports at most `2` (`window_transport2`). -/
theorem triple_holder_le {N : ℕ} [NeZero N] {G : GaugeGroup N} {RW : ℕ} (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) {m n : ℕ}
    {Yc σ : Set (Tor (ellT S.L S.mT))} {ccube cE γ β : ℝ} {RX : ℕ} (hc0 : 0 ≤ ccube)
    (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    {ι : Type} [Fintype ι] (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (P : Cube S hM hR → ι → Site (SequenceAverages.N0 S) → Prop)
    (hP : ∀ q i z, z ∈ enl q 5 → P q i z)
    (hsz : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → enl q 9 ⊆ YSigma (S := S) m n Yc σ →
      sp S.L S.k q.1 ^ 2 * supIn f (P q) ≤ γ ∧ sp S.L S.k q.1 ^ 2 * holdIn q.1 Φ.U β f (P q) (enl q 9) ≤ γ) :
    retainedTripleSetHolder (retainedTripleSetEnlargement (ZSigma hD m n Yc σ)) Φ.U (fun _ => 1) β (-2) f ≤
      5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLβ : (1 : ℝ) ≤ (S.L : ℝ) ^ (2 * β) := Real.one_le_rpow hL1 (by linarith only [hβ])
  have hR0 : 0 ≤ 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ := by positivity
  unfold retainedTripleSetHolder
  refine Real.iSup_le (fun y => ?_) hR0
  dsimp only
  rw [one_mul]
  have hX0 : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-(-2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) _
  by_cases hC : ∃ z₀, S.ef z₀ ∈ retainedTripleSetEnlargement (ZSigma hD m n Yc σ) ∧
      Blocks.dinf y.1 z₀ < S.L ^ S.toDomSeq.sc y.1
  · obtain ⟨z₀, hz₀, hyz⟩ := hC
    obtain ⟨q, hq, hY, hsy, hwin5⟩ := window_cube hD hR' h12 y hz₀ hyz
    have hy5 : y.1 ∈ enl q 5 := hwin5 y.1 (by rw [RetainedUnit.dinf_self_zero]; exact pow_pos S.Lpos _)
    obtain ⟨hs1, hs2⟩ := hsz q hq hY
    have hMs0 := supIn_nonneg f (P q)
    have hMh0 := holdIn_nonneg β q.1 Φ.U f (P q) (enl q 9)
    have hW := window_holder_le Φ.U f hβ (retainedTripleSetEnlargement (ZSigma hD m n Yc σ)) y q.1 hsy (P q)
      (enl q 9) (fun i z hz => hP q i z (hwin5 z hz))
      (fun x x' path hx hx' hp => by
        obtain ⟨hpi, htr⟩ := window_transport2 hD h12 h10 hc0 hΦ hq hY y hy5 hsy x x' path hx hx' hp
        exact ⟨hpi, fun Z => (htr Z).trans
          (mul_le_mul_of_nonneg_right (exp_transport_le_two hc2) (norm_nonneg _))⟩)
      (fun i z h => le_supIn f (P q) h) (fun a ha => le_holdIn β q.1 Φ.U f (P q) (enl q 9) ha) hMs0 hMh0
    have hsp2 : 0 ≤ sp S.L S.k q.1 ^ 2 := by positivity
    have hfin : sp S.L S.k q.1 ^ 2 * (supIn f (P q) + (S.L : ℝ) ^ (2 * β) *
        (holdIn q.1 Φ.U β f (P q) (enl q 9) + 3 * supIn f (P q))) ≤ 5 * (S.L : ℝ) ^ (2 * β) * γ := by
      have e : sp S.L S.k q.1 ^ 2 * (supIn f (P q) + (S.L : ℝ) ^ (2 * β) *
          (holdIn q.1 Φ.U β f (P q) (enl q 9) + 3 * supIn f (P q))) =
          sp S.L S.k q.1 ^ 2 * supIn f (P q) + (S.L : ℝ) ^ (2 * β) *
            (sp S.L S.k q.1 ^ 2 * holdIn q.1 Φ.U β f (P q) (enl q 9) + 3 * (sp S.L S.k q.1 ^ 2 * supIn f (P q))) := by
        ring
      rw [e]
      have h1 : (S.L : ℝ) ^ (2 * β) * (sp S.L S.k q.1 ^ 2 * holdIn q.1 Φ.U β f (P q) (enl q 9) +
          3 * (sp S.L S.k q.1 ^ 2 * supIn f (P q))) ≤ (S.L : ℝ) ^ (2 * β) * (4 * γ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hs1, hs2]) (by positivity)
      have h2 : γ ≤ (S.L : ℝ) ^ (2 * β) * γ := le_mul_of_one_le_left hγ hLβ
      linarith only [hs1, h1, h2]
    have hW' := hW
    dsimp only at hW'
    refine hW'.trans ?_
    calc (S.L : ℝ) ^ 4 * sp S.L S.k q.1 ^ 2 * (supIn f (P q) + (S.L : ℝ) ^ (2 * β) *
          (holdIn q.1 Φ.U β f (P q) (enl q 9) + 3 * supIn f (P q)))
        = (S.L : ℝ) ^ 4 * (sp S.L S.k q.1 ^ 2 * (supIn f (P q) + (S.L : ℝ) ^ (2 * β) *
          (holdIn q.1 Φ.U β f (P q) (enl q 9) + 3 * supIn f (P q)))) := by ring
      _ ≤ (S.L : ℝ) ^ 4 * (5 * (S.L : ℝ) ^ (2 * β) * γ) := mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ := by ring
  · -- no window meets the enlargement: the suprema are over empty sets
    refine le_trans (mul_le_mul_of_nonneg_left (add_nonpos (Real.sSup_nonpos ?_) (Real.sSup_nonpos ?_)) hX0) ?_
    · rintro _ ⟨i, x, hx, rfl⟩
      exact absurd ⟨x, hx⟩ hC
    · rintro _ ⟨i, x, x', path, hx, -, -, -, -, rfl⟩
      exact absurd ⟨x, hx⟩ hC
    · rw [mul_zero]; exact hR0

/-- **The data of the triple on the enlargement of `Z(σ)`** (core, proof of `prop:parameter-field`, "The triple",
(b); F594): at a quadruple admissible for `𝔔_X` on `Y(σ)` whose forms take values in `𝔤^c` on `Y(σ)`, `K`
antisymmetric, the second entry `(K, ψ, p)` satisfies (b) of the triple with `γ'' = 5L⁴L^{2β}γ`. -/
theorem triple_data {N : ℕ} [NeZero N] {G : GaugeGroup N} {RW : ℕ} (hR' : 12 * S.L ≤ S.R)
    (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) {m n : ℕ}
    {Yc σ : Set (Tor (ellT S.L S.mT))} {ccube cE γ β : ℝ} {RX : ℕ} (hc0 : 0 ≤ ccube)
    (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    (hK : ∀ i j x, x ∈ YSigma (S := S) m n Yc σ → Φ.K i j x ∈ G.lieC ∧ Φ.K i j x = -Φ.K j i x)
    (hψ : ∀ x, x ∈ YSigma (S := S) m n Yc σ → Φ.ψ x ∈ G.lieC)
    (hp : ∀ i x, x ∈ YSigma (S := S) m n Yc σ → Φ.p i x ∈ G.lieC) :
    RetainedTripleSetData (G := G) (retainedTripleSetEnlargement (ZSigma hD m n Yc σ)) Φ.U (Φ.K, Φ.ψ, Φ.p) β
      (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) := by
  have hY : ∀ x, S.ef x ∈ retainedTripleSetEnlargement (ZSigma hD m n Yc σ) → x ∈ YSigma (S := S) m n Yc σ :=
    fun x hx => by
      obtain ⟨q, -, hY, hx5⟩ := enlargement_cube hD hR' h12 hx
      exact hY (enl_mono q (by norm_num) hx5)
  have hplaq : ∀ (q : Cube S hM hR) (i : Fin 4 × Fin 4) z, z ∈ enl q 5 → plaqIn (enl q 9) i z := fun q i z hz =>
    ⟨enl_mono q (by norm_num) hz, enl_mono q (by norm_num) (enl_add_unit hz i.1),
      enl_mono q (by norm_num) (enl_add_unit hz i.2),
      enl_mono q (by norm_num) (enl_add_unit (enl_add_unit hz i.1) i.2)⟩
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  refine ⟨fun i j x hx => hK i j x (hY x hx), fun x hx => hψ x (hY x hx), fun i x hx => hp i x (hY x hx),
    triple_holder_le hD hR' h12 h10 hc0 hc2 hβ hγ hΦ _ (fun q => plaqIn (enl q 9)) hplaq
      (fun q hq hYq => ?_),
    triple_holder_le hD hR' h12 h10 hc0 hc2 hβ hγ hΦ _ (fun q => siteIn (enl q 9))
      (fun q _ z hz => enl_mono q (by norm_num) hz) (fun q hq hYq => ?_), ?_⟩
  · obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hYq)
    simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
    have h := vx_parts hv.2
    exact ⟨h.1.le, h.2.1.le⟩
  · obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hYq)
    simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
    have h := vx_parts hv.2
    exact ⟨h.2.2.1.le, h.2.2.2.1.le⟩
  · -- the values of `p`: the scales of the points of the enlargement are at most `j(□) + 1`
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨i, x, hx, rfl⟩
    obtain ⟨q, hq, hYq, hx5⟩ := enlargement_cube hD hR' h12 hx
    obtain ⟨-, hv⟩ := hΦ q 0 hq (Nat.zero_le _) (by simpa using hYq)
    simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
    have h5 := (vx_parts hv.2).2.2.2.2
    have hsc := (scale_of_enl hD hq (r := 5) (by have := S.three_le_L; omega)
      (by have := S.three_le_L; omega) hx5).2
    have hle : ‖Φ.p i x‖ ≤ supIn Φ.p (bondIn (enl q 9)) :=
      le_supIn Φ.p (bondIn (enl q 9)) ⟨enl_mono q (by norm_num) hx5, enl_mono q (by norm_num) (enl_add_unit hx5 i)⟩
    have hvs : vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
      unfold vectorBlockSpacing sp; simp only [SequenceAverages.a0]; ring
    have hsp1 : sp S.L S.k (S.toDomSeq.sc x) ≤ (S.L : ℝ) * sp S.L S.k q.1 := by
      have : (S.L : ℝ) * sp S.L S.k q.1 = sp S.L S.k (q.1 + 1) := by unfold sp; ring
      rw [this]; exact sp_le_of_le hsc
    have hs0 := (Lattices.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc x)).le
    have hq0 := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
    have hw : landauSiteWeight (S := S) (fun _ => (1 : ℝ)) x = 1 := rfl
    rw [hw, one_mul, hvs, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hp3 : sp S.L S.k (S.toDomSeq.sc x) ^ 3 ≤ (S.L : ℝ) ^ 3 * sp S.L S.k q.1 ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hs0 hsp1 3
    have hL3 : (S.L : ℝ) ^ 3 ≤ 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) := by
      have hLβ : (1 : ℝ) ≤ (S.L : ℝ) ^ (2 * β) := Real.one_le_rpow hL1 (by linarith only [hβ])
      have h34 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have h4 : 0 ≤ (S.L : ℝ) ^ 4 := by positivity
      nlinarith only [hLβ, h34, h4]
    calc sp S.L S.k (S.toDomSeq.sc x) ^ 3 * ‖Φ.p i x‖
        ≤ (S.L : ℝ) ^ 3 * sp S.L S.k q.1 ^ 3 * supIn Φ.p (bondIn (enl q 9)) :=
          mul_le_mul hp3 hle (norm_nonneg _) (by positivity)
      _ = (S.L : ℝ) ^ 3 * (sp S.L S.k q.1 ^ 3 * supIn Φ.p (bondIn (enl q 9))) := by ring
      _ ≤ (S.L : ℝ) ^ 3 * γ := mul_le_mul_of_nonneg_left h5.le (by positivity)
      _ ≤ 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ := mul_le_mul_of_nonneg_right hL3 hγ

end WalkFamilies
end CoreLean

end
