import CoreLean.PropagatorsCorTheorem
import CoreLean.SchauderInput

/-! The scalar Schauder estimate on the concrete Dirichlet Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
  PairConcrete Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- A closed fine-lattice cube with radius measured in the spacing of its center. -/
def schauderCube (y : Bp S) (c : ℕ) : Set Fine :=
  {x | Blocks.dinf x y.1 ≤ c * S.L ^ S.toDomSeq.sc y.1}

/-- Hypothesis (a), with the local gauge extended by the identity. -/
def RetainedSchauderLocalGauge (G : GaugeGroup N) (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) : Prop :=
  ∃ (u : Fine → Matˣ) (A : Forms),
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ schauderCube y 4, u x = 1) ∧
    (∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      A i x ∈ G.lieC ∧ spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧
      (V.gauge u) i x = expU (Complex.I • ((a₀ : ℂ) • A i x))) ∧
    ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a₀ : ℂ) RelativeAverage.oneC j (A i) x‖ ≤ 1 / 32

/-- Hypothesis (b), with the supremum taken on the determining block of the site. -/
def RetainedSchauderConstraint (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (qQ : ℝ) : Prop :=
  ∀ x ∈ schauderCube y 4,
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    ∀ (f : Scalars) (M : ℝ), 0 ≤ M →
      (∀ z ∈ block[p], ‖f z‖ ≤ M) →
      ‖constraintOp0 S (fun _ => True) logM V 1 f x‖ ≤ qQ * M / spacing[p] ^ 2

/-- The scalar estimate on the physical Green response at the original configuration. -/
def RetainedSchauderClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (r β qQ BS : ℝ) : Prop :=
  ∀ (y p : Bp S), schauderCube y (4 + S.L) ⊆ S.ef ⁻¹' ΩD →
    RetainedSchauderLocalGauge G V y → RetainedSchauderConstraint V y qQ →
    ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
      BlockHolderCutoff S y β ζ Z₀ Zβ →
    ∀ (f : Scalars), (∀ z, f z ∈ G.lieC) → (∀ z ∉ block[p], f z = 0) →
    ∀ μ ν : Fin 4,
      let G' := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      let v := G' (Dbw (a₀ : ℂ) V μ f)
      holderNorm S.L (S.toDomSeq.sc y.1) V β
        (fun (_ : Unit) => hmulL ζ (Dfw (a₀ : ℂ) V ν v)) ≤
        BS * (Zβ + Z₀) * Real.exp (-(r * dB S y p)) *
          (holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => f) + ‖f‖)

/-- The retained propagator hypotheses and both alternatives, with the
Schauder constant chosen before the sequence, domain, and configuration. -/
def RetainedSchauderTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (c₄ : ℝ) : Prop :=
  ∃ m_sf mW R₁ : ℕ, 2 ≤ m_sf ∧ m_sf ≤ mW ∧ 10 ≤ L ^ mW ∧ 21 * L ≤ R₁ ∧
    ∃ a r : ℝ, 0 < a ∧ a ≤ 1 / (32 * (L : ℝ)) ∧
      a ≤ c₄ / (30 * Real.sqrt N * (L : ℝ) ^ 5) ∧ 0 < r ∧
    ∀ β qQ : ℝ, 0 < β → β < 1 → 1 ≤ qQ →
    ∃ BS : ℝ, 0 < BS ∧
      ∀ S : SeqDom, S.L = L → R₁ ≤ S.R →
      (4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) → 16 ≤ ellT S.L S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
        ((mW ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
          (m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedSchauderClaims hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)) r β qQ BS

set_option maxHeartbeats 2000000 in
-- The fine-lattice representation of the precision removes the Lie projection.
/-- On the retained sites the physical scalar Green operator solves the
uncompressed equation for a Lie-algebra-valued source. -/
theorem retained_scalar_green_equation {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (hInv : RetainedPropagatorInvertible hG ΩD V)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (g : Scalars) (hg : ∀ x, g x ∈ G.lieC) (x : Fine) (hx : x ∈ S.ef ⁻¹' ΩD) :
    let v := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) g
    Lap (a₀ : ℂ) V v x = g x - constraintOp0 S (fun _ => True) logM V 1 v x := by
  intro v
  let D := S.ef ⁻¹' ΩD
  let P := piF0 hG D
  let π := piF0 hG (Set.univ : Set Fine)
  let Δ := DeltaP S (fun _ => True) logM V 1
  have hvP : P v = v := (Gp_supp S hG V 1 D (fun _ => True) logM g).1
  have hvπ : π v = v := by
    funext z
    have hz := congrFun hvP z
    change D.indicator (fun x => piProj hG (v x)) z = v z at hz
    change Set.univ.indicator (fun x => piProj hG (v x)) z = v z
    rw [Set.indicator_of_mem (Set.mem_univ z)]
    by_cases hD : z ∈ D
    · simpa only [Set.indicator_of_mem hD] using hz
    · have hvz : v z = 0 := by simpa only [Set.indicator_of_notMem hD] using hz.symm
      rw [hvz]
      exact RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem
  have hComm := DeltaS_comm_pi S hG V (Wf S V)
    (fun i z Z => proj_Ad hG (hV i z) Z) (fun y hy z hz Z => proj_Ad hG (hW y hy z hz) Z)
  have hΔπ : π (Δ v) = Δ v := by
    dsimp only [Δ]
    rw [DeltaP_eq S V, LinearMap.smul_apply, map_smul, hComm v, hvπ]
  have hUnit : IsUnit (ckern P Δ) := hInv.1
  have hCompressed : P (Δ v) = P g :=
    P_T_cinv (P := P) (T := Δ) (piF0_idem hG D) hUnit g
  have he : Δ v x = g x := by
    rw [← congrFun hΔπ x]
    have h := congrFun hCompressed x
    have hxD : x ∈ D := hx
    change D.indicator (fun z => piProj hG (Δ v z)) x =
      D.indicator (fun z => piProj hG (g z)) x at h
    change Set.univ.indicator (fun z => piProj hG (Δ v z)) x = g x
    simpa only [Set.indicator_of_mem (Set.mem_univ x), Set.indicator_of_mem hxD,
      RelativeAverage.piProj_self hG (hg x)] using h
  change Lap (a₀ : ℂ) V v x + constraintOp0 S (fun _ => True) logM V 1 v x = g x at he
  exact eq_sub_of_add_eq he

/-- The scalar divergence response in the local gauge, with the actual
constraint term transported from the original configuration. -/
theorem retained_schauder_gauged_equation {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (hInv : RetainedPropagatorInvertible hG ΩD V)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (u : Fine → Matˣ) (μ : Fin 4) (f : Scalars) (hf : ∀ x, f x ∈ G.lieC)
    (x : Fine) (hx : x ∈ S.ef ⁻¹' ΩD) :
    let v := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (Dbw (a₀ : ℂ) V μ f)
    Lap (a₀ : ℂ) (V.gauge u) (AdF0 u v) x =
      Dbw (a₀ : ℂ) (V.gauge u) μ (AdF0 u f) x -
        AdF0 u (constraintOp0 S (fun _ => True) logM V 1 v) x := by
  intro v
  have hDbw (z : Fine) : Dbw (a₀ : ℂ) V μ f z ∈ G.lieC := by
    let M := G.lieCSubmodule hG
    exact M.smul_mem _ (M.sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV μ _)) (hf _)) (hf z))
  have h := retained_scalar_green_equation hG V hInv hV hW _ hDbw x hx
  rw [Lap_gauge, Dbw_gauge]
  change Ad (u x) (Lap (a₀ : ℂ) V v x) = Ad (u x) (Dbw (a₀ : ℂ) V μ f x) -
    Ad (u x) (constraintOp0 S (fun _ => True) logM V 1 v x)
  rw [h, Ad_sub]

/-- Sites of the enlarged cube have determining blocks within one scale
and within the distance used in the Schauder input estimate. -/
theorem retained_schauder_cube_geometry
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 1 ∧
      S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc y.1 + 1 ∧
      dB S y p ≤ 4 * S.L * (4 + 2 * S.L) := by
  intro p
  let j := S.toDomSeq.sc y.1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hLp : (0 : ℝ) < S.L := by linarith
  have hSeparation : (5 + (S.L : ℝ)) * S.L ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := mul_nonneg (show 0 ≤ (S.L : ℝ) by positivity)
      (show 0 ≤ 3 * (S.L : ℝ) - 5 by linarith)
    nlinarith only [h, hRM]
  have hxR : (Blocks.dinf y.1 x : ℝ) ≤ (4 + S.L) * (S.L : ℝ) ^ j := by
    rw [Blocks.dinf_comm]
    exact_mod_cast hx
  have hxR' : (Blocks.dinf y.1 x : ℝ) < (5 + S.L) * (S.L : ℝ) ^ j := by
    linarith only [hxR, pow_pos hLp j]
  have hΩ : S.ef x ∈ S.Ω (j - 1) := by
    apply S.layer_bonds_i (c := 5 + S.L) hSeparation (S.toDomSeq.sc_le y.1) (S.ef_mem_sc y.1)
    rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    rw [Blocks.dinf_comm x y.1]
    calc
      _ < ((5 + S.L) * (S.L : ℝ) ^ j) * eta S.L S.k :=
        mul_lt_mul_of_pos_right hxR' (eta_pos (k := S.k) S.Lpos)
      _ = _ := by unfold sp; dsimp only [j]; ring
  have hLower : j - 1 ≤ S.toDomSeq.sc x :=
    (S.toDomSeq.mem_iff x _).1 (S.mem_toDomSeq_Ω.2 hΩ)
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show (1 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) by
      nlinarith only [hRM, hL3, sq_nonneg ((S.L : ℝ) - 3)])
  have hUpper : S.toDomSeq.sc x ≤ j + 1 := by
    apply S.sc_le_succ_of_near hRM1
    refine hxR.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hLp.le _))
    linarith only [hSeparation, hL3, mul_nonneg (show 0 ≤ (S.L : ℝ) - 1 by linarith)
      (show 0 ≤ 5 + (S.L : ℝ) by positivity)]
  have hSite := S.dF_le_near (c := 5 + S.L) hSeparation y.1 x hxR'
  have hLength : (Blocks.d1 y.1 x : ℝ) ≤ 4 * (4 + S.L) * (S.L : ℝ) ^ j := by
    have hh : (Blocks.d1 y.1 x : ℝ) ≤ 4 * (Blocks.dinf y.1 x : ℝ) := by
      exact_mod_cast d1_le_four_dinf S y.1 x
    linarith only [hh, hxR]
  have hPow : (S.L : ℝ) ^ j ≤ (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL (by omega)
  have hSite' : S.dF y.1 x ≤ 4 * S.L * (4 + S.L) := by
    refine hSite.trans ((div_le_iff₀ (pow_pos hLp _)).2 ?_)
    exact hLength.trans ((mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ 4 * (4 + (S.L : ℝ)))).trans_eq (by ring))
  have hCenter : dB S y p ≤ 4 * S.L * (4 + 2 * S.L) := by
    change S.dF y.1 (bc S.toDomSeq x) ≤ _
    have hTriangle := S.dF_triangle y.1 x (bc S.toDomSeq x)
    have hbc := dF_bc_le S x
    nlinarith only [hTriangle, hSite', hbc, hL3, sq_nonneg ((S.L : ℝ) - 3)]
  have hp : S.toDomSeq.sc p.1 = S.toDomSeq.sc x := sc_bc S.toDomSeq x
  refine ⟨?_, ?_, hCenter⟩
  · rw [hp]
    exact Nat.le_succ_of_pred_le hLower
  · rwa [hp]

/-- The whole determining block of a site in the inner cube lies in the
enlarged cube of the Schauder estimate. -/
theorem retained_schauder_block_in_cube
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) (x : Fine) (hx : x ∈ schauderCube y 4) :
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    (↑block[p] : Set Fine) ⊆ schauderCube y (4 + S.L) := by
  intro p z hz
  have hx' : x ∈ schauderCube y (4 + S.L) := by
    unfold schauderCube at hx ⊢
    exact hx.trans (Nat.mul_le_mul_right _ (by omega))
  have hScale := (retained_schauder_cube_geometry hRM y x hx').2.1
  have hzP := dinf_le_half S hz
  have hxP : Blocks.dinf x p.1 ≤ Blocks.half S.L (S.toDomSeq.sc p.1) :=
    dinf_le_half S (mem_blk_bc S x)
  have hDist : Blocks.dinf z x ≤ S.L ^ S.toDomSeq.sc p.1 := by
    have hh := Blocks.dinf_triangle z p.1 x
    rw [Blocks.dinf_comm p.1 x] at hh
    have hh' := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    omega
  have hPow : S.L ^ S.toDomSeq.sc p.1 ≤ S.L * S.L ^ S.toDomSeq.sc y.1 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right S.Lpos hScale
  change Blocks.dinf z y.1 ≤ (4 + S.L) * S.L ^ S.toDomSeq.sc y.1
  rw [add_mul, add_comm]
  exact (Blocks.dinf_triangle z x y.1).trans (Nat.add_le_add (hDist.trans hPow) hx)

/-- The common coefficient for transferring the scalar block estimates to the cube. -/
def retainedSchauderInputConstant (L : ℕ) (r B₀ B'₀ : ℝ) : ℝ :=
  Real.exp (r * (4 * (L : ℝ) * (4 + 2 * L))) * max 1 (max (B₀ * L) B'₀)

set_option maxHeartbeats 2400000 in
-- Apply the common physical block estimates to the single nonzero source component.
/-- The scalar value and gradient inputs to the interior estimate. -/
theorem retained_schauder_cube_input {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β ε B₀ Bβ B'₀ B'β : ℝ}
    (hProp : ScalarPhysicalPropagatorClaims hG ΩD U V r β ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p : Bp S) (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hSupp : ∀ z ∉ block[p], f z = 0) (μ : Fin 4) :
    let G' := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let v := G' (Dbw (a₀ : ℂ) V μ f)
    let Λ := holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => f) + ‖f‖
    let T := retainedSchauderInputConstant S.L r B₀ B'₀ * Real.exp (-(r * dB S y p)) * Λ
    ∀ x ∈ schauderCube y (4 + S.L),
      ‖v x‖ ≤ T * spacing[y] ∧ ∀ b κ, ‖physicalScalarDifference S V b κ v x‖ ≤ T := by
  classical
  intro G' v Λ T x hx
  let pₓ : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let h := holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => f)
  let d := 4 * (S.L : ℝ) * (4 + 2 * S.L)
  let W := retainedSchauderInputConstant S.L r B₀ B'₀
  let F : Fin 4 → Scalars := fun j => if j = μ then f else 0
  have h₀ : 0 ≤ h := holderNorm_nonneg
  have hΛ : ‖f‖ ≤ Λ := le_add_of_nonneg_left h₀
  have hF (i : Fin 4) (z : Fine) : F i z ∈ G.lieC := by
    by_cases hi : i = μ
    · simpa only [F, ite_eq_left hi] using hf z
    · rw [show F i z = 0 by simp only [F, ite_eq_right hi, Pi.zero_apply]]
      exact (G.lieCSubmodule hG).zero_mem
  have hFVal (i : Fin 4) (z : Fine) : ‖F i z‖ ≤ ‖f‖ := by
    by_cases hi : i = μ
    · simpa only [F, ite_eq_left hi] using norm_le_pi_norm f z
    · simp only [F, ite_eq_right hi, Pi.zero_apply, norm_zero, norm_nonneg]
  have hFSupp (i : Fin 4) (z : Fine) (hz : z ∉ block[p]) : F i z = 0 := by
    by_cases hi : i = μ
    · simpa only [F, ite_eq_left hi] using hSupp z hz
    · simp only [F, ite_eq_right hi, Pi.zero_apply]
  have hFHolder (i : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => F i) ≤ h := by
    by_cases hi : i = μ
    · simp only [F, ite_eq_left hi, h, le_refl]
    · refine (holderNorm_le_iff h₀).2 fun _ z z' γ _ _ _ => ?_
      simpa only [F, ite_eq_right hi, Pi.zero_apply, Ad, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        norm_zero, mul_zero] using h₀
  have hDiv : physicalScalarDivergence S V false F = Dbw (a₀ : ℂ) V μ f := by
    unfold physicalScalarDivergence
    rw [Finset.sum_eq_single μ]
    · rw [show F μ = f by simp only [F, ite_eq_left rfl], physicalScalarDifference_apply]
      rfl
    · intro i _ hi
      rw [show F i = 0 by simp only [F, ite_eq_right hi], map_zero]
    · simp
  obtain ⟨_, hScale, hDist⟩ := retained_schauder_cube_geometry hRM y x hx
  have ha (q : Bp S) : 0 < spacing[q] := mul_pos (a0_pos S) (aB_pos S q)
  have hSpacing : spacing[pₓ] ≤ S.L * spacing[y] := by
    have hp : aB S pₓ ≤ (S.L : ℝ) * aB S y := by
      unfold aB
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hScale
    exact (mul_le_mul_of_nonneg_left hp (a0_pos S).le).trans_eq (by ring)
  have hTri : dB S y p ≤ dB S y pₓ + dB S pₓ p := S.dF_triangle y.1 pₓ.1 p.1
  have hWval : Real.exp (r * d) * (B₀ * S.L) ≤ W := by
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hWgrad : Real.exp (r * d) * (B'₀ * 1) ≤ W := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  constructor
  · have hb := (hProp.sourcePointwise pₓ p x (mem_blk_bc S x) true false μ
      F ‖f‖ (norm_nonneg _) hF hFVal).1 hFSupp
    rw [hDiv] at hb
    have hv : ‖v x‖ ≤ B₀ * spacing[pₓ] * Real.exp (-(r * dB S pₓ p)) * ‖f‖ := by
      exact hb.trans_eq (by ring)
    exact (InteriorSchauder.schauder_input hB₀ (ha pₓ).le hSpacing (ha y).le hr hTri hDist
      (norm_nonneg _) hΛ hWval hv).trans_eq (by dsimp only [W, T]; ring)
  · intro b κ
    have hb := (hProp.sourcePointwise pₓ p x (mem_blk_bc S x) b false κ
      F ‖f‖ (norm_nonneg _) hF hFVal).2 (fun i z hz =>
        hFSupp i z (fun hz' => (not_lt.mpr hz) (dinf_lt_of_blk S hz'))) h h₀ hFHolder
    rw [hDiv] at hb
    have hv : ‖physicalScalarDifference S V b κ v x‖ ≤
        B'₀ * 1 * Real.exp (-(r * dB S pₓ p)) * Λ := by
      exact hb.trans_eq (by dsimp only [Λ, h]; ring)
    exact (InteriorSchauder.schauder_input hB'₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1 * 1) (by norm_num) hr hTri hDist
      (add_nonneg h₀ (norm_nonneg _)) le_rfl hWgrad hv).trans_eq (by dsimp only [W, T]; ring)

omit [NeZero N] in
/-- The constraint remainder on the inner cube has the manuscript bound
from the supremum of the response on the enlarged cube. -/
theorem retained_schauder_cube_constraint (V : Config N (SequenceAverages.N0 S))
    {qQ T : ℝ} (hqQ : 0 ≤ qQ) (hT : 0 ≤ T)
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) (hConstraint : RetainedSchauderConstraint V y qQ) (v : Scalars)
    (hv : ∀ z ∈ schauderCube y (4 + S.L), ‖v z‖ ≤ T * spacing[y])
    (x : Fine) (hx : x ∈ schauderCube y 4) :
    ‖constraintOp0 S (fun _ => True) logM V 1 v x‖ ≤ qQ * (S.L : ℝ) ^ 2 * T / spacing[y] := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx' : x ∈ schauderCube y (4 + S.L) := by
    exact hx.trans (Nat.mul_le_mul_right _ (by omega))
  have hScale := (retained_schauder_cube_geometry hRM y x hx').1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith
  have ha (z : Bp S) : 0 < spacing[z] := mul_pos (a0_pos S) (aB_pos S z)
  have hai : spacing[y] / S.L ≤ spacing[p] := by
    apply (div_le_iff₀ hLp).2
    have hPow : aB S y ≤ (S.L : ℝ) * aB S p := by
      unfold aB
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL hScale
    exact (mul_le_mul_of_nonneg_left hPow (a0_pos S).le).trans_eq (by ring)
  have hM : 0 ≤ T * spacing[y] := mul_nonneg hT (ha y).le
  have h := hConstraint x hx v (T * spacing[y]) hM
    (fun z hz => hv z (retained_schauder_block_in_cube hRM y x hx hz))
  have h' : ‖constraintOp0 S (fun _ => True) logM V 1 v x‖ ≤ qQ * spacing[p]⁻¹ ^ 2 * (T * spacing[y]) := by
    exact h.trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)
  exact (InteriorSchauder.rho_bound hqQ hai (ha y) hL hT le_rfl h' hM).trans_eq (by
    rw [div_eq_mul_inv]
    ring)

end

end CoreLean.WalkLocal
