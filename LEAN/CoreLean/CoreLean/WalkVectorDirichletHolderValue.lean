import CoreLean.WalkVectorDirichletGreenValueL2
import CoreLean.WalkVectorDirichletBackwardSeries
import CoreLean.WalkVectorDirichletValueWeighted
import CoreLean.HolderTelescope
import CoreLean.SFHolderGrad

/-! Local transported Hölder bounds from physical vector gradient estimates. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

/-- The transport along any path no longer than the block spacing, with an endpoint
in the enlarged block, has the indicated operator-norm bound. -/
def VectorBlockTransports (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (y : Bp T) (A : ℝ) : Prop :=
  ∀ (x : Site (SequenceAverages.N0 T)) (γ : List (Bond (SequenceAverages.N0 T))),
    (Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 ∨
      Blocks.dinf (pend x γ) y.1 < T.L ^ T.toDomSeq.sc y.1) →
    Transports.IsPath x γ → γ.length ≤ T.L ^ T.toDomSeq.sc y.1 →
    ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ A * ‖Z‖

private theorem bondDiff_eq_signed_gradient (U : Config N (SequenceAverages.N0 S))
    (v : Forms) (i : Fin 4) (b : Bnd) :
    bondDiff U (v i) b =
      (SequenceAverages.a0 S : ℂ) • vectorSignedDiff b.pos (SequenceAverages.a0 S : ℂ) U b.dir v i b.site := by
  have ha : (SequenceAverages.a0 S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [vectorSignedDiff_apply]
  rcases b with ⟨x, μ, e⟩
  cases e <;> simp only [bondDiff, Bond.plus, Config.val, signedDiff, Bool.false_eq_true,
    ite_true, ite_false, Dfw, Dbw, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Real background transports and a scale-controlled complex fluctuation
give the local bound for every prefix of a shortest path. -/
theorem vectorBlockTransports_expMul
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (A' : Forms) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ μ x, (V μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α : ℝ} (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq A' α) (y : Bp S) :
    VectorBlockTransports S (expMul 1 A' V) y 2 := by
  intro x γ hx hγ hLen Z
  let j := S.toDomSeq.sc y.1
  have hj : j ≤ S.toDomSeq.k := S.toDomSeq.sc_le y.1
  have hy : y.1 ∈ S.toDomSeq.Ω j := (S.toDomSeq.mem_iff y.1 j).2 le_rfl
  obtain ⟨p, hp, hpy⟩ : ∃ p, (p = x ∨ ∃ b ∈ γ, p = b.site ∨ p = b.plus) ∧
        Blocks.dinf p y.1 ≤ S.L ^ j := by
    rcases hx with hx | hx
    · exact ⟨x, Or.inl rfl, hx.le⟩
    · by_cases hEmpty : γ = []
      · subst γ
        exact ⟨x, Or.inl rfl, hx.le⟩
      · obtain ⟨b, hb, he⟩ := pend_mem hγ hEmpty
        exact ⟨pend x γ, Or.inr ⟨b, hb, Or.inr he⟩, hx.le⟩
  exact (transports_near S.toDomSeq normLike_opNorm hRM A' V hV hα hReg hj hγ hLen hp hy hpy Z).1.1

set_option maxHeartbeats 3500000 in
/-- A weighted first-gradient bound controls all transported differences on
an enlarged output block. The physical gradient contributes one fine
spacing along each bond and one block spacing in the coefficient. -/
theorem vector_block_holder_of_weighted_gradient
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (y p : Bp S) {β σ A B : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hTrans : VectorBlockTransports S U y A) (v : Forms)
    (hGrad : ∀ e i ν z, ‖vectorSignedDiff e (SequenceAverages.a0 S : ℂ) U ν v i z‖ ≤
      B * SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc z *
        Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i : Fin 4) (x x' : Fine) (γ : List Bnd)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
    (hγ : IsShortest x x' γ) :
    let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    ‖Ad (U.hol γ) (v i x') - v i x‖ ≤
      ((Blocks.d1 x x' : ℝ) / a) ^ β *
        (A * B * S.L * Real.exp (ε * (8 * S.L) + σ * (8 * S.L + 2)) *
          (SequenceAverages.a0 S * a) ^ 2 * Real.exp (-(σ * S.dF y.1 p.1))) := by
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let s := SequenceAverages.a0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(σ * S.dF y.1 p.1))
  let V := B * S.L * Real.exp (ε * (8 * S.L) + σ * (8 * S.L + 2)) * (s * a) ^ 2 * E
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha : 0 < a := by dsimp only [a]; positivity
  have hV : 0 ≤ V := by dsimp only [V, E]; positivity
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  obtain ⟨hpath, hend, hlen⟩ := hγ
  have hPrefix (π : List Bnd) (hπ : π <+: γ) (Z : Mat) :
      ‖Ad (1 : Matˣ) (Ad (U.hol π) Z)‖ ≤ A * ‖Z‖ := by
    rw [Ad_one]
    have hP : Transports.IsPath x π := by
      obtain ⟨l, hl⟩ := hπ
      exact (isPath_append.mp (hl.symm ▸ hpath)).1
    exact hTrans x π (Or.inl hx) hP (hπ.length_le.trans (hlen.trans_le hd)) Z
  have hT := telescope_le U (v i) γ x 1 hpath hPrefix
  rw [Ad_one, hend] at hT
  have hterm (b : Bnd) (hb : b ∈ γ) : ‖bondDiff U (v i) b‖ ≤ V / a := by
    let z := b.site
    have hstep : Blocks.d1 x z ≤ Blocks.d1 x x' := hlen ▸ (path_ends hpath b hb).1
    have hz : (Blocks.dinf z y.1 : ℝ) < 2 * a := by
      have ht : Blocks.dinf z y.1 ≤ Blocks.dinf z x + Blocks.dinf x y.1 := Blocks.dinf_triangle _ _ _
      have hs : Blocks.dinf z x ≤ Blocks.d1 x z := by
        rw [Blocks.dinf_comm]
        exact Blocks.dinf_le_d1 _ _
      have hh : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1 := by omega
      dsimp only [a]
      exact_mod_cast hh
    have hDy : S.dF y.1 z ≤ 8 * S.L := dF_cube_le S hRM hz
    have hDb : S.dF y.1 (bc S.toDomSeq z) ≤ 8 * S.L + 2 := by
      linarith only [S.dF_triangle y.1 z (bc S.toDomSeq z), hDy, dF_bc_le (S := S) z]
    have hSc : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ S.L * a * Real.exp (ε * (8 * S.L)) := by
      refine ((pow_sc_le_dF S y.1 z).1).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDy hε)) (by positivity)
    have hExp : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤
        Real.exp (σ * (8 * S.L + 2)) * E := by
      dsimp only [E]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := (S.dF_triangle y.1 (bc S.toDomSeq z) p.1).trans (add_le_add_left hDb (S.dF (bc S.toDomSeq z) p.1))
      linarith only [mul_le_mul_of_nonneg_left h hσ]
    rw [bondDiff_eq_signed_gradient, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (hGrad b.pos i b.dir z) hs.le).trans ?_
    calc
      _ ≤ s * (B * s * (S.L * a * Real.exp (ε * (8 * S.L))) * (Real.exp (σ * (8 * S.L + 2)) * E)) := by
        gcongr
      _ = V / a := by
        dsimp only [V]
        rw [Real.exp_add]
        field_simp [ha.ne']
  have hsum : (γ.map fun b => ‖bondDiff U (v i) b‖).sum ≤ γ.length * (V / a) := by
    have h := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff U (v i) b‖) (V / a)
      (fun t ht => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        exact hterm b hb)
    simpa only [List.length_map, nsmul_eq_mul] using h
  let r := (Blocks.d1 x x' : ℝ) / a
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one ha).mpr (by dsimp only [a]; exact_mod_cast hd)
  have hpow : r ≤ r ^ β := LocalLaplacian.rpow_ge_self hr hr₁ hβ₀ hβ₁
  refine hT.trans ((mul_le_mul_of_nonneg_left hsum hA).trans ?_)
  rw [hlen]
  calc
    _ = r * (A * V) := by dsimp only [r]; ring
    _ ≤ r ^ β * (A * V) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hA hV)
    _ = _ := by dsimp only [r, V, E]; ring



/-- The product estimate for a cutoff on an enlarged block. A pair
with only its final site in the block uses the full path transport
bound and the scalar cutoff modulus. -/
theorem vector_cutoff_holder_le_of_local (U : Config N (SequenceAverages.N0 S))
    (y : Bp S) (v : Forms) (ζ : Fine → ℝ) {β A M D Φ₀ Φβ : ℝ}
    (hA : 1 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) (hΦ₀ : 0 ≤ Φ₀) (hΦβ : 0 ≤ Φβ)
    (hTrans : VectorBlockTransports S U y A)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0)
    (hζ₀ : ∀ x, |ζ x| ≤ Φ₀)
    (hζβ : ∀ x x', Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 →
      |ζ x' - ζ x| ≤ Φβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β)
    (hV : ∀ i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖v i x‖ ≤ M)
    (hMod : ∀ i x x' (γ : List Bnd), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (U.hol γ) (v i x') - v i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β * D) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun i x => (ζ x : ℂ) • v i x) ≤
      Φ₀ * D + A * Φβ * M := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine (holderNorm_le_iff (by positivity)).2 fun i x x' γ hne hd hγ => ?_
  rw [term_le_iff hne S.Lpos]
  let r := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  change ‖Ad (U.hol γ) ((ζ x' : ℂ) • v i x') - (ζ x : ℂ) • v i x‖ ≤ _
  by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
  · have he : Ad (U.hol γ) ((ζ x' : ℂ) • v i x') - (ζ x : ℂ) • v i x =
        (ζ x' : ℂ) • (Ad (U.hol γ) (v i x') - v i x) +
          ((ζ x' - ζ x : ℝ) : ℂ) • v i x := by
      rw [Ad_smul]
      push_cast
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ := mul_le_mul (hζ₀ x') (hMod i x x' γ hx hne hd hγ) (norm_nonneg _) hΦ₀
    have h₂ := mul_le_mul (hζβ x x' hd) (hV i x hx) (norm_nonneg _) (mul_nonneg hΦβ hr)
    refine (add_le_add h₁ h₂).trans ?_
    change Φ₀ * (r * D) + Φβ * r * M ≤ r * (Φ₀ * D + A * Φβ * M)
    have h := mul_le_mul_of_nonneg_right hA (show 0 ≤ Φβ * r * M by positivity)
    linarith only [h]
  · have h₀ := hζ x (le_of_not_gt hx)
    by_cases hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1
    · have hLen : γ.length ≤ S.L ^ S.toDomSeq.sc y.1 := hγ.2.2.trans_le hd
      have hp : Blocks.dinf (pend x γ) y.1 < S.L ^ S.toDomSeq.sc y.1 := by rw [hγ.2.1]; exact hx'
      have ht := hTrans x γ (Or.inr hp) hγ.1 hLen (v i x')
      have hφ := hζβ x x' hd
      rw [h₀, sub_zero] at hφ
      rw [h₀, Complex.ofReal_zero, zero_smul, sub_zero, Ad_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul hφ (ht.trans (mul_le_mul_of_nonneg_left (hV i x' hx') hA₀))
        (norm_nonneg _) (mul_nonneg hΦβ hr)).trans ?_
      change (Φβ * r) * (A * M) ≤ r * (Φ₀ * D + A * Φβ * M)
      have h := mul_nonneg hr (mul_nonneg hΦ₀ hD)
      linarith only [h]
    · rw [h₀, hζ x' (le_of_not_gt hx')]
      simp [Ad]
      positivity

open WalkBridge PartitionUnity SmallFieldDecay SequenceOperators CompressedInverse BlockCalc

variable {G : GaugeGroup N} (hG : G.LieInput)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms

set_option maxHeartbeats 3800000 in
/-- The compressed vector Green operator has a transported local Hölder
bound of physical order two for an undifferentiated source. -/
theorem vector_dirichlet_green_value_holder_of_remainder (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlink : ∀ k z (Z : Mat), ‖Ad (U k z)⁻¹ Z‖ ≤ 2 * ‖Z‖) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (y : Bp S) {β K : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K)
    (hTrans : VectorBlockTransports S U y K) (i : Fin 4) (x x' : Fine) (γ : List Bnd)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hγ : IsShortest x x' γ) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : CLM := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : CLM) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    let u := cinv P Δ J
    let s := (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let B := max (96 : ℝ) (192 * S.L * Real.exp (5 * σ)) *
      vectorCutoffGradientConstant S N Bv Bg ρ C * c * m
    ‖Ad (U.hol γ) (u i x') - u i x‖ ≤
      ((Blocks.d1 x x' : ℝ) / s) ^ β *
        (K * B * S.L * Real.exp (ε * (8 * S.L) + σ * (8 * S.L + 2)) *
          (a * s) ^ 2 * Real.exp (-(σ * S.dF y.1 p.1))) := by
  dsimp only
  intro hRn hInverse hRemainder
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc : CLM := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let u := cinv P Δ J
  let T := vectorCutoffGradientConstant S N Bv Bg ρ C
  let B := max (96 : ℝ) (192 * S.L * Real.exp (5 * σ)) * T * c * m
  have hT : 0 ≤ T := by dsimp only [T, vectorCutoffGradientConstant]; positivity
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hsum y)
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ max 96 (192 * S.L * Real.exp (5 * σ)) :=
      (by norm_num : (0 : ℝ) ≤ 96).trans (le_max_left _ _)
    dsimp only [B]
    positivity
  have ha := SequenceAverages.a0_pos S
  have hGrad (d : Bool) (j μ : Fin 4) (z : Fine) :
      ‖vectorSignedDiff d (a : ℂ) U μ u j z‖ ≤ B * a * (S.L : ℝ) ^ S.toDomSeq.sc z *
        Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) := by
    let W := T * c * m * a * (S.L : ℝ) ^ S.toDomSeq.sc z *
      Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1))
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    cases d
    · have h := (vector_dirichlet_green_Dbw_weighted hG hM hR hme heM hD U hM3 hRM
        hlink hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR
        p J hm hJ j μ z hRn hInverse hRemainder).2
      refine (h.trans_eq ?_).trans ((mul_le_mul_of_nonneg_right (le_max_right (96 : ℝ) (192 * (S.L : ℝ) * Real.exp (5 * σ))) hW).trans_eq ?_)
      · dsimp only [W, T]; ring
      · dsimp only [W, B]; ring
    · have h := (vector_dirichlet_green_Dfw_weighted hG hM hR hme heM hD U hM3
        hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR
        p J hm hJ j μ z hRn hInverse hRemainder).2
      refine (h.trans_eq ?_).trans ((mul_le_mul_of_nonneg_right (le_max_left (96 : ℝ) (192 * (S.L : ℝ) * Real.exp (5 * σ))) hW).trans_eq ?_)
      · dsimp only [W, T]; ring
      · dsimp only [W, B]; ring
  exact vector_block_holder_of_weighted_gradient hRM U y p hβ₀ hβ₁ hσ hK hB hTrans
    u hGrad i x x' γ hx hne hd hγ


set_option maxHeartbeats 4400000 in
/-- The undifferentiated inverse with a cutoff on the enlarged output
block, in the transported Hölder norm at the block scale. -/
theorem vector_dirichlet_green_cutoff_value_holder_of_remainder (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlink : ∀ k z (Z : Mat), ‖Ad (U k z)⁻¹ Z‖ ≤ 2 * ‖Z‖) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (y : Bp S) {β K Φ₀ Φβ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hK : 1 ≤ K)
    (hΦ₀ : 0 ≤ Φ₀) (hΦβ : 0 ≤ Φβ) (hTrans : VectorBlockTransports S U y K)
    (ζ : Fine → ℝ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0)
    (hζ₀ : ∀ x, |ζ x| ≤ Φ₀)
    (hζβ : ∀ x x', Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 →
      |ζ x' - ζ x| ≤ Φβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : CLM := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : CLM) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    let u := cinv P Δ J
    let s := (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let B := max (96 : ℝ) (192 * S.L * Real.exp (5 * σ)) *
      vectorCutoffGradientConstant S N Bv Bg ρ C * c * m
    let D₀ := K * B * S.L * Real.exp (ε * (8 * S.L) + σ * (8 * S.L + 2)) *
      (a * s) ^ 2 * Real.exp (-(σ * S.dF y.1 p.1))
    let M := (96 * (8 * Real.sqrt N * Bv) * c * m) * (S.L : ℝ) ^ 2 *
      Real.exp (2 * (ε * (8 * S.L)) + σ * (8 * S.L + 2)) *
      (a * s) ^ 2 * Real.exp (-(σ * S.dF y.1 p.1))
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun i x => (ζ x : ℂ) • u i x) ≤
      Φ₀ * D₀ + K * Φβ * M := by
  dsimp only
  intro hRn hInv hRemainder
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc : CLM := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let u := cinv P Δ J
  let s := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(σ * S.dF y.1 p.1))
  let T := vectorCutoffGradientConstant S N Bv Bg ρ C
  let B := max (96 : ℝ) (192 * S.L * Real.exp (5 * σ)) * T * c * m
  let D₀ := K * B * S.L * Real.exp (ε * (8 * S.L) + σ * (8 * S.L + 2)) * (a * s) ^ 2 * E
  let M := (96 * (8 * Real.sqrt N * Bv) * c * m) * (S.L : ℝ) ^ 2 *
    Real.exp (2 * (ε * (8 * S.L)) + σ * (8 * S.L + 2)) * (a * s) ^ 2 * E
  have ha := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans (hsum y)
  have hT : 0 ≤ T := by dsimp only [T, vectorCutoffGradientConstant]; positivity
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ max 96 (192 * S.L * Real.exp (5 * σ)) :=
      (by norm_num : (0 : ℝ) ≤ 96).trans (le_max_left _ _)
    dsimp only [B]
    positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀, E]; positivity
  have hM₀ : 0 ≤ M := by dsimp only [M, E]; positivity
  change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun i x => (ζ x : ℂ) • u i x) ≤
    Φ₀ * D₀ + K * Φβ * M
  refine vector_cutoff_holder_le_of_local U y u ζ hK hM₀ hD₀ hΦ₀ hΦβ hTrans hζ hζ₀ hζβ ?_ ?_
  · intro i z hz
    have hz2 : (Blocks.dinf z y.1 : ℝ) < 2 * s := by
      have hh : (Blocks.dinf z y.1 : ℝ) < s := by dsimp only [s]; exact_mod_cast hz
      linarith only [hh, hs]
    have hDy : S.dF y.1 z ≤ 8 * S.L := dF_cube_le S hRM hz2
    have hDb : S.dF y.1 (bc S.toDomSeq z) ≤ 8 * S.L + 2 := by
      linarith only [S.dF_triangle y.1 z (bc S.toDomSeq z), hDy, dF_bc_le (S := S) z]
    have hSc : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ S.L * s * Real.exp (ε * (8 * S.L)) :=
      (pow_sc_le_dF S y.1 z).1.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDy hε)) (by positivity))
    have hExp : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤
        Real.exp (σ * (8 * S.L + 2)) * E := by
      dsimp only [E]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := (S.dF_triangle y.1 (bc S.toDomSeq z) p.1).trans
        (add_le_add_left hDb (S.dF (bc S.toDomSeq z) p.1))
      linarith only [mul_le_mul_of_nonneg_left h hσ]
    have h := (vector_dirichlet_green_value_weighted hG hM hR hme heM hD U hM3 hBv hρ hKernel
      hτ hσ hσρ hστ hb hcR hsmall hsum hsumR p J hm hJ i z hRn hInv hRemainder).2
    calc
      _ ≤ 96 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc z) ^ 2) *
          c * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) * m := h
      _ ≤ 96 * (8 * Real.sqrt N * Bv * (a * (S.L * s * Real.exp (ε * (8 * S.L)))) ^ 2) *
          c * (Real.exp (σ * (8 * S.L + 2)) * E) * m := by
        gcongr
      _ = M := by
        dsimp only [M]
        rw [Real.exp_add, show 2 * (ε * (8 * S.L)) = (ε * (8 * S.L)) + (ε * (8 * S.L)) by ring,
          Real.exp_add]
        ring
  · intro i x x' γ hx hne hd hγ
    exact vector_dirichlet_green_value_holder_of_remainder hG hM hR hme heM hD U hM3 hRM hlink
      hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR p J hm hJ
      y hβ₀ hβ₁ hK₀ hTrans i x x' γ hx hne hd hγ hRn hInv hRemainder

end WalkLocal
end CoreLean

