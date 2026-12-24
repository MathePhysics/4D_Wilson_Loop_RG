/-
`prop:sf-vector` of BALABAN_CORE.tex for a Dirichlet domain `Ω_D`, the hypothesis (H2) of `prop:sf-bounds`: for
`u = G_D(J + D^*_𝐔K)`, i.e. `π_Du = u` and `π_DT_D(𝐔)u = π_D(J + D^*_𝐔K)` with `π_D = piF1 hG Ω_D`, the local
equation of `localEqn_G` holds at the sites of `Ω_D⁻`, the sites whose four forward bonds are bonds of `Ω_D` (the
compression keeps the components of `T_D(𝐔)u` at those bonds only). For a wide domain `Ω_1 ⊂ Ω_D⁻`.

* `ΩDm`, `piF1_apply_mem`, `localEqn_G_dir`;
* `hFu_G_dir` (the far term with `P_D`);
* `VecHypD`, `sfbHyp_dir`, `values_dir`, `gradient_dir` (`prop:sf-vector` with `Ω_D⁻ ⊃ Ω_1`);
* `piF1_expA_dir`, `piF1_pair1V_dir`, `vecHyp_dir` (at the concrete operator);
* `piF1_src_pi_dir`, `H1_of_decay_dir` (the hypothesis (H1) from the decay of `decay_U_comp_dir`).
-/
module

public import CoreLean.SFVectorH2
public import CoreLean.SFVectorH1
public import CoreLean.SFVectorF
public import CoreLean.SFVectorBounds
public import CoreLean.SFVectorTorus
public import CoreLean.SFDirichletConj

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian PartitionUnity RegularAverages AxialStraightLattice
  BoxGeometry ConcretePairing

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- `Ω_D⁻`: the sites of `Ω_D` whose four forward bonds are bonds of `Ω_D`. -/
def ΩDm (ΩD : Set (Site NF)) : Set (Site NF) := {x | x ∈ ΩD ∧ ∀ μ, x + unit NF μ ∈ ΩD}

lemma piF1_apply_mem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Site NF)}
    (A : Fin 4 → Site NF → Mat) {μ : Fin 4} {x : Site NF} (hx : x ∈ ΩD) (hx' : x + unit NF μ ∈ ΩD) :
    piF1 hG ΩD A μ x = piProj hG (A μ x) := by
  simp [piF1, bondsOf, Set.indicator_apply, hx, hx']

/-- **(H2) for `G_D`**: `Δ_𝐔u = πJ + D^*_𝐔(πK) + 𝒵u + 𝒩u + 𝓕u` at the sites of `Ω_D⁻`, for `π_Du = u` and
`π_DT_D(𝐔)u = π_D(J + D^*_𝐔K)`. -/
theorem localEqn_G_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat))
    (ΩD : Set (Site NF))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat)
    (v : Fin 4 → Site NF → Mat) (hv : piF1 hG ΩD v = v)
    (hT : piF1 hG ΩD (TUD S hG X W ΩD QOp v) = piF1 hG ΩD (J + DsU S X K)) :
    LocalEqn S X (ΩDm S ΩD) v (fun k x => piProj hG (J k x)) (fun k ν x => piProj hG (K ν k x)) (Zop S hG X v)
      (fun k x => -piProj hG (QOp v k x))
      (fun k x => piProj hG (Dfw 1 (cfgX X) k (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) x)) (Zc S hG X) := by
  refine ⟨fun x hx k => ?_, fun z => Zop_rep S hG X v z⟩
  obtain ⟨hxD, hxD'⟩ := hx
  have hneg : ∀ Z : Mat, piProj hG (-Z) = -piProj hG Z := fun Z => by simpa using proj_smul hG (-1) Z
  have hsub : ∀ Y Z : Mat, piProj hG (Y - Z) = piProj hG Y - piProj hG Z := fun Y Z => by
    rw [sub_eq_add_neg, proj_add, hneg, ← sub_eq_add_neg]
  -- `u = πu` pointwise (at the bonds of `Ω_D` by `hv`, and `u = 0` elsewhere)
  have hvk : v k = piF0 hG Set.univ (v k) := by
    rw [piF0_univ_eq]; funext z
    have := congrFun (congrFun hv k) z
    by_cases hz : z ∈ bondsOf ΩD k
    · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hz] at this
      exact this.symm
    · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hz] at this
      rw [← this]
      simpa using (proj_smul hG 0 (0 : Mat)).symm
  have hL : Lap 1 (cfgX X) (v k) x = piProj hG (Lap 1 (cfgX X) (v k) x) := by
    conv_lhs => rw [hvk]
    exact Lap_comm_pi S hG (cfgX X) hUc (v k) x
  have hT' := congrFun (congrFun hT k) x
  rw [piF1_apply_mem S hG _ hxD (hxD' k), piF1_apply_mem S hG _ hxD (hxD' k)] at hT'
  -- the pieces of `T_D(𝐔)u`
  have hTU : TUD S hG X W ΩD QOp v k x = hessLin a1 hG (by simp [a1]) (cfgX X) v k x +
      D0L a1 (cfgX X) (Ds1L a1 (cfgX X) v) k x -
        D0L a1 (cfgX X) (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) k x + QOp v k x := by
    simp only [TUD, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      Pi.add_apply, Pi.sub_apply]
    abel
  have hZ := Zop_apply' S hG X v k x
  have hDs : piProj hG (DsU S X K k x) = Ds1 1 (cfgX X) (fun ν x => piProj hG (K ν k x)) x := by
    simp only [DsU, Ds1]
    rw [proj_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Dbw_comm_pi S hG (cfgX X) hUc, piF0_univ_eq]
  have hD0 : D0L a1 (cfgX X) (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) k x =
      Dfw 1 (cfgX X) k (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) x := by
    simp [D0L_apply, D0, a1]
  have hLa : Lap a1 (cfgX X) (v k) x = Lap 1 (cfgX X) (v k) x := by simp [a1]
  rw [hTU] at hT'
  rw [hLa] at hZ
  rw [hL, ← hDs, ← hD0]
  set A := hessLin a1 hG (by simp [a1]) (cfgX X) v k x
  set B := D0L a1 (cfgX X) (Ds1L a1 (cfgX X) v) k x
  set Pp := D0L a1 (cfgX X) (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) k x
  set Lp := Lap 1 (cfgX X) (v k) x
  have hT2 : piProj hG (A + B - Pp) + piProj hG (QOp v k x) = piProj hG (J k x) + piProj hG (DsU S X K k x) := by
    rw [← proj_add, ← proj_add]; exact hT'
  rw [hsub, proj_add] at hT2
  rw [hsub, proj_add] at hZ
  rw [hZ, show piProj hG (J k x) = piProj hG A + piProj hG B - piProj hG Pp + piProj hG (QOp v k x) -
    piProj hG (DsU S X K k x) by rw [hT2]; abel]
  abel

/-- `π_D(πJ + D^*_𝐔πK) = π_D(J + D^*_𝐔K)` for links in `G^c`. -/
lemma piF1_src_pi_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (ΩD : Set (Site NF)) (J : Fin 4 → Site NF → Mat)
    (K : Fin 4 → Fin 4 → Site NF → Mat) :
    piF1 hG ΩD ((fun μ x => piProj hG (J μ x)) + DsU S X (fun ν μ x => piProj hG (K ν μ x))) =
      piF1 hG ΩD (J + DsU S X K) := by
  funext μ x
  by_cases hx : x ∈ bondsOf ΩD μ
  · have e := congrFun (congrFun (piF1_src_pi S hG X hUc J K) μ) x
    rw [piF1_univ_apply, piF1_univ_apply] at e
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
    exact e
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]

/-- **(H1) for `G_D`**: from the decay bound `√(‖∇e^φv‖² + ‖e^φv‖_w²) ≤ c⁻¹(‖e^φJ‖_{w⁻¹} + 3L‖e^φK‖)` for all
`πv = v`, `πT(𝐔)v = π(J + D^*_𝐔K)` and weights of the rate `δ₁`, the hypothesis (H1) of `prop:sf-bounds` holds for
`u = v`, `f = πJ`, `g_kν = πK_νk` with `C_* = 6Lc⁻¹ + 1`. -/
theorem H1_of_decay_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (ΩD : Set (Site NF)) (T : Module.End ℂ (Fin 4 → Site NF → Mat)) {c δ₁ : ℝ} (hc : 0 < c)
    (hdec : ∀ ph : Site NF → ℝ, (∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') →
      ∀ (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat),
        piF1 hG ΩD v = v → piF1 hG ΩD (T v) = piF1 hG ΩD (J + DsU S X K) →
          √(gradNorm S (expA S ph v) + wnorm S (expA S ph v)) ≤
            c⁻¹ * (√(wInv S (expA S ph J)) + 3 * S.L * √(Knorm S ph K)))
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat)
    (hv : piF1 hG ΩD v = v) (hT : piF1 hG ΩD (T v) = piF1 hG ΩD (J + DsU S X K))
    (ph : Site NF → ℝ) (hph : ∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') :
    √(wN S (eF S ph v)) + √(dN S (eF S ph v)) ≤
      (6 * S.L * c⁻¹ + 1) * (√(fN S ph (fun k x => piProj hG (J k x))) +
        √(gN S ph (fun k ν x => piProj hG (K ν k x)))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set J' : Fin 4 → Site NF → Mat := fun μ x => piProj hG (J μ x)
  set K' : Fin 4 → Fin 4 → Site NF → Mat := fun ν μ x => piProj hG (K ν μ x)
  have hT' : piF1 hG ΩD (T v) = piF1 hG ΩD (J' + DsU S X K') := by
    rw [hT, piF1_src_pi_dir S hG X hUc ΩD]
  have h := hdec ph hph J' K' v hv hT'
  have heF : eF S ph v = expA S ph v := rfl
  rw [gradNorm_eq, wnorm_eq, wInv_expA, Knorm_eq, ← mul_add, Real.sqrt_mul hN0.le, Real.sqrt_mul hN0.le,
    Real.sqrt_mul hN0.le] at h
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  set a := wN S (eF S ph v)
  set b := dN S (eF S ph v)
  set F := fN S ph J'
  set Gg := gN S ph (fun k ν x => K' ν k x)
  have ha : 0 ≤ a := wN_nonneg S _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have h2 : √(b + a) ≤ c⁻¹ * (√F + 3 * S.L * √Gg) := by
    rw [heF] at *
    have : √(N : ℝ) * √(b + a) ≤ √(N : ℝ) * (c⁻¹ * (√F + 3 * S.L * √Gg)) := by
      calc √(N : ℝ) * √(b + a) ≤ c⁻¹ * (√(N : ℝ) * √F + 3 * S.L * (√(N : ℝ) * √Gg)) := h
        _ = √(N : ℝ) * (c⁻¹ * (√F + 3 * S.L * √Gg)) := by ring
    exact le_of_mul_le_mul_left this hsN
  have hsum : √a + √b ≤ 2 * √(b + a) := by
    have h1 : √a ≤ √(b + a) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √b ≤ √(b + a) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hF := Real.sqrt_nonneg F
  have hG := Real.sqrt_nonneg Gg
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  calc √a + √b ≤ 2 * (c⁻¹ * (√F + 3 * S.L * √Gg)) := hsum.trans (by linarith)
    _ ≤ (6 * S.L * c⁻¹) * (√F + √Gg) := by nlinarith [mul_nonneg hci hF, mul_nonneg hci hG]
    _ ≤ (6 * S.L * c⁻¹ + 1) * (√F + √Gg) := by nlinarith

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {δ : ℝ} {ΩD : Set (Site (SequenceAverages.N0 S))}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

lemma CPg_nonneg_dir [NeZero N] : 0 ≤ CPg S N δ α₁ := by
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaB S N δ) := by unfold Summation.ContSeq.c1; positivity
  have hc2 : 0 ≤ (S.toContSeq).c1 (1 / 2) (7 / 16 * thetaB S N δ) := by unfold Summation.ContSeq.c1; positivity
  have hγ : 0 < gammaB N := by unfold gammaB; positivity
  unfold CPg; positivity

/-- **The hypothesis `hFu` of `prop:sf-bounds` for `𝓕u = πD_𝐔P(𝐔)D^*_𝐔u`**. -/
theorem hFu_G_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
    (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ gammaB N / 4)
    (hRMθs : 32 * Real.log S.L / (thetaB S N δ / 2) ≤ RMS)
    (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ) ≤ RMS)
    (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ) {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδθ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ)) (v : Fin 4 → Site NF → Mat) (z : Site NF) :
    √(nsq fun k => piProj hG (Dfw 1 (cfgX X) k (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) z)) ≤
      8 * S.L * Real.exp (7 / 8 * thetaB S N δ) * CPg S N δ α₁ * ((S.L : ℝ) ^ (2 * jj z))⁻¹ *
        ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x') := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hθ := H.thetaB_pos (N := N)
  have hC := H.CPg_nonneg_dir (N := N)
  set θ := thetaB S N δ
  set Cp := CPg S N δ α₁
  -- the bound of one component
  set B : ℝ := Cp * ((S.L : ℝ) ^ jj z)⁻¹ * ∑ x', ((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
    Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x') with hB
  have hk : ∀ k, hs (piProj hG (Dfw 1 (cfgX X) k (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) z)) ≤ B := by
    intro k
    refine (hs_proj_le hG _).trans ?_
    have h := H.gradPDs_bound hRMb hRMs4 hsmallT hRMθs hRMθc k v z
    simp only [sc_bc] at h
    exact h
  refine (sqrt_nsq_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
  -- the comparison of the terms
  have hL' : ((4 : ℕ) : ℝ) * (Cp * ((S.L : ℝ) ^ jj z)⁻¹ * ∑ x', ((S.L : ℝ) ^ jj x')⁻¹ *
      ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) *
        ∑ μ : Fin 4, hs (v μ x')) =
      ∑ x', (4 : ℝ) * (Cp * (((S.L : ℝ) ^ jj z)⁻¹ * (((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
        Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x')))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    push_cast; ring
  rw [hL', Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ => ?_
  set d := S.dF z x'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  have hdd : d ≤ S.dF (bc S.toDomSeq z) (bc S.toDomSeq x') + 4 := by
    have e1 := dF_bc_le S z
    have e2 : S.dF (bc S.toDomSeq x') x' ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S x'
    have t1 := S.dF_triangle z (bc S.toDomSeq z) x'
    have t2 := S.dF_triangle (bc S.toDomSeq z) (bc S.toDomSeq x') x'
    linarith
  have hE1 : Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) ≤
      Real.exp (7 / 8 * θ) * Real.exp (-(7 / 32 * θ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hP := pow_sc_le S z x'
  have hpz : (0 : ℝ) < (S.L : ℝ) ^ jj z := by positivity
  have hpx : (0 : ℝ) < (S.L : ℝ) ^ jj x' := by positivity
  -- `a_z⁻¹a_{x'}⁻¹ ≤ L e^{(log L/RM)d}a_z⁻²`
  have hA : ((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹ ≤
      S.L * Real.exp (Real.log S.L / RMS * d) * ((S.L : ℝ) ^ (2 * jj z))⁻¹ := by
    have h2 : (S.L : ℝ) ^ (2 * jj z) = (S.L : ℝ) ^ jj z * (S.L : ℝ) ^ jj z := by rw [pow_mul', sq]
    have e : ((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹ =
        ((S.L : ℝ) ^ jj z * (S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj z / (S.L : ℝ) ^ jj x') := by
      field_simp
    have hdiv : (S.L : ℝ) ^ jj z / (S.L : ℝ) ^ jj x' ≤ S.L * Real.exp (Real.log S.L / RMS * d) := by
      rw [div_le_iff₀ hpx]
      calc (S.L : ℝ) ^ jj z ≤ (S.L : ℝ) ^ jj x' * S.L * Real.exp (Real.log S.L / RMS * d) := hP
        _ = _ := by ring
    rw [h2, e, mul_comm (S.L * Real.exp (Real.log S.L / RMS * d))]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hE2 : Real.exp (Real.log S.L / RMS * d) * Real.exp (-(7 / 32 * θ * d)) ≤ Real.exp (-(2 * δ₁ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hsum := sum_hs_le_two_sqrt (fun μ => v μ x')
  have hq0 : 0 ≤ ((S.L : ℝ) ^ (4 * jj x'))⁻¹ := by positivity
  have hs0 : 0 ≤ ∑ μ : Fin 4, hs (v μ x') := sum_nonneg fun _ _ => hs_nonneg _
  have hn0 : 0 ≤ √(nsq fun k => v k x') := Real.sqrt_nonneg _
  calc (4 : ℝ) * (Cp * (((S.L : ℝ) ^ jj z)⁻¹ * (((S.L : ℝ) ^ jj x')⁻¹ * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x'))))
      = 4 * Cp * (((S.L : ℝ) ^ jj z)⁻¹ * ((S.L : ℝ) ^ jj x')⁻¹) * ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(7 / 32 * θ * S.dF (bc S.toDomSeq z) (bc S.toDomSeq x'))) * ∑ μ : Fin 4, hs (v μ x') := by ring
    _ ≤ 4 * Cp * (S.L * Real.exp (Real.log S.L / RMS * d) * ((S.L : ℝ) ^ (2 * jj z))⁻¹) *
          ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * (Real.exp (7 / 8 * θ) * Real.exp (-(7 / 32 * θ * d))) *
            (2 * √(nsq fun k => v k x')) := by gcongr
    _ = 8 * S.L * Real.exp (7 / 8 * θ) * Cp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * (((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          (Real.exp (Real.log S.L / RMS * d) * Real.exp (-(7 / 32 * θ * d))) * √(nsq fun k => v k x')) := by ring
    _ ≤ 8 * S.L * Real.exp (7 / 8 * θ) * Cp * ((S.L : ℝ) ^ (2 * jj z))⁻¹ * (((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(2 * δ₁ * d)) * √(nsq fun k => v k x')) := by gcongr

end ScalarHyp

/-- The hypotheses of `prop:sf-vector` in the fine model for a Dirichlet domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`. -/
structure VecHypD [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat))
    (ΩD : Set (Site NF)) (α₁ η δ0 δ₁ c CN : ℝ) : Prop where
  H : ScalarHyp S X α₁ W η ΩD δ0
  hwide : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD
  hUc : ∀ μ x, cfgX X μ x ∈ G.complexified
  hα512 : α₁ ≤ 1 / 512
  hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1
  hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1
  hδ₁0 : 0 < δ₁
  hδ₁L : δ₁ ≤ 1 / (128 * S.L)
  hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0)
  hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS
  hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS
  hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0
  hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS
  hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS
  hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4
  hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS
  hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS
  hc : 0 < c
  hCN : 0 ≤ CN
  hdec : ∀ ph : Site NF → ℝ, (∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') →
    ∀ (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat),
      piF1 hG ΩD v = v → piF1 hG ΩD (TUD S hG X W ΩD QOp v) = piF1 hG ΩD (J + DsU S X K) →
        √(gradNorm S (expA S ph v) + wnorm S (expA S ph v)) ≤
          c⁻¹ * (√(wInv S (expA S ph J)) + 3 * S.L * √(Knorm S ph K))
  hQloc : ∀ (u : Fin 4 → Site NF → Mat) (x : Site NF), 2 ≤ jj x → ∀ z,
    InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 8 z →
      ‖SFBox.liftM (N := N) (fun k x' => (((S.L : ℝ) ^ jj x) ^ 2 : ℝ) • (-piProj hG (QOp u k x'))) z‖ ≤
        CN * pn ((S.L : ℝ) ^ jj x)⁻¹ (QF ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) (8 + 2 * S.L)) 2
          (fun z => ‖SFBox.liftM (N := N) u z‖)

namespace VecHypD

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {α₁ η δ0 δ₁ c CN : ℝ}
  (V : VecHypD S hG X W QOp ΩD α₁ η δ0 δ₁ c CN)
include V

lemma hRML : (S.L : ℝ) < RMS := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h8 := V.H.hRM8
  have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := le_self_pow₀ hL1 (by norm_num)
  linarith

lemma CsV_ge_one : 1 ≤ CsV S N δ0 α₁ c := by
  have hL : (0 : ℝ) ≤ S.L := by positivity
  have := V.H.CPg_nonneg_dir (N := N)
  have hc := inv_nonneg.2 V.hc.le
  have h1 : 0 ≤ 6 * (S.L : ℝ) * c⁻¹ := by positivity
  have h2 : 0 ≤ 8 * (S.L : ℝ) * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ := by positivity
  unfold CsV; linarith

lemma proj_zero' : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)

lemma nsq_proj_le (w : Fin 4 → Mat) : nsq (fun k => piProj hG (w k)) ≤ nsq w := by
  unfold nsq
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← hs_sq, ← hs_sq]
  exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2

/-- **The hypotheses of `prop:sf-bounds` for `G_D`** (`prop:sf-vector`, `m = 4`). -/
theorem sfbHyp_dir {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG ΩD v = v)
    (hT : piF1 hG ΩD (TUD S hG X W ΩD QOp v) = piF1 hG ΩD (J + DsU S X K)) :
    SFBHyp S X α₁ (ΩDm S ΩD) δ₁ (CsV S N δ0 α₁ c) CN v (fun k x => piProj hG (J k x))
      (fun k ν x => piProj hG (K ν k x)) (Zop S hG X v) (fun k x => -piProj hG (QOp v k x))
      (fun k x => piProj hG (Dfw 1 (cfgX X) k (Pop S X W ΩD (Ds1L a1 (cfgX X) v)) x)) (Zc S hG X) y' F Γ := by
  have hθ := V.H.thetaB_pos (N := N)
  have hCP := V.H.CPg_nonneg_dir (N := N)
  have hL : (0 : ℝ) ≤ S.L := by positivity
  refine ⟨V.H.hX, V.H.hα0, V.H.hα, V.H.hRM8, V.hRMs₁, V.hRM1₁, V.hδ₁0, V.hδ₁L, V.hwide,
    V.CsV_ge_one, V.hCN, hy', hF, hΓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx; rw [hJs k x hx, V.proj_zero']
  · intro k μ x hx; rw [hKs μ k x hx, V.proj_zero']
  · intro x; exact (V.nsq_proj_le _).trans (hJb x)
  · intro μ x; exact (V.nsq_proj_le (fun k => K μ k x)).trans (hKb μ x)
  · intro ph hph
    have h := H1_of_decay_dir S hG X V.hUc ΩD (TUD S hG X W ΩD QOp) V.hc V.hdec J K v hv hT ph hph
    refine h.trans ?_
    have h0 : 0 ≤ √(fN S ph fun k x => piProj hG (J k x)) + √(gN S ph fun k ν x => piProj hG (K ν k x)) := by
      positivity
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h2 : 0 ≤ 8 * (S.L : ℝ) * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ := by positivity
    unfold CsV; linarith
  · exact localEqn_G_dir S hG X W QOp ΩD V.hUc J K v hv hT
  · intro x _ z hz
    exact hZs_Zc S G hG V.hRML V.H.hRM8 V.H.hX V.H.hα0 V.hα512 V.hω V.hαZ x z hz
  · intro x hj z hz
    exact V.hQloc v x hj z hz
  · intro z
    have h := V.H.hFu_G_dir hG V.hRMb V.hRMs4 V.hsmallT V.hRMθs V.hRMθc V.hRMF V.hδ₁0.le V.hδ₁θ v z
    refine h.trans ?_
    have h0 : 0 ≤ ((S.L : ℝ) ^ (2 * jj z))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
        Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x') := by positivity
    have hle : 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ ≤ CsV S N δ0 α₁ c := by
      have hc := inv_nonneg.2 V.hc.le
      have h1 : 0 ≤ 6 * (S.L : ℝ) * c⁻¹ := by positivity
      unfold CsV; linarith
    calc 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ * ((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')
        = 8 * S.L * Real.exp (7 / 8 * thetaB S N δ0) * ScalarHyp.CPg S N δ0 α₁ * (((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')) := by
          ring
      _ ≤ CsV S N δ0 α₁ c * (((S.L : ℝ) ^ (2 * jj z))⁻¹ *
          ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF z x')) * √(nsq fun k => v k x')) :=
          mul_le_mul_of_nonneg_right hle h0
      _ = _ := by ring

/-- **`thm:small-field`(viii), the values of `G`** in the fine model: for `J`, `K` supported in `Δ̃(y')` with
`|J| ≤ F`, `|K_μ| ≤ Γ`, and `z ∈ Δ(y)`, `|G(J + D^*_𝐔K)(z)| ≤ C_ve^{-(7/8)δ₁d(y, y')}(a_j²F + a_jΓ)`. -/
theorem values_dir {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat}
    {K : Fin 4 → Fin 4 → Site NF → Mat} {F Γ : ℝ} (hF : 0 ≤ F) (hΓ : 0 ≤ Γ)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2) (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG ΩD v = v)
    (hT : piF1 hG ΩD (TUD S hG X W ΩD QOp v) = piF1 hG ΩD (J + DsU S X K)) :
    √(nsq fun k => v k z) ≤ Cv S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
      ((S.L : ℝ) ^ (2 * jj y) * F + (S.L : ℝ) ^ jj y * Γ) :=
  (V.sfbHyp_dir hy' hF hΓ hJs hKs hJb hKb hv hT).values hy hz

/-- **`thm:small-field`(viii), the gradient of `G`** in the fine model: for `J` supported in `Δ̃(y')` with
`|J| ≤ F` and `z ∈ Δ(y)`, `|D_{𝐔,ν}GJ(z)| ≤ C_ge^{-(7/8)δ₁d(y, y')}a_jF`. -/
theorem gradient_dir {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {J : Fin 4 → Site NF → Mat} {F : ℝ} (hF : 0 ≤ F)
    (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG ΩD v = v)
    (hT : piF1 hG ΩD (TUD S hG X W ΩD QOp v) = piF1 hG ΩD (J + DsU S X 0)) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤
      Cg S δ₁ (CsV S N δ0 α₁ c) CN α₁ * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * ((S.L : ℝ) ^ jj y * F + 0) := by
  have Hb := V.sfbHyp_dir hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb
    (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  exact Hb.gradient (fun k μ x => V.proj_zero') hy hz ν

end VecHypD

/-- `π_D` commutes with the weights `e^φ`. -/
lemma piF1_expA_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF)) (ψ : Site NF → ℝ)
    (A : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) :
    piF1 hG ΩD (expA S ψ A) = expA S ψ (piF1 hG ΩD A) := by
  funext μ x
  by_cases hx : x ∈ bondsOf ΩD μ
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx, expA, proj_smul]
  · simp [piF1, Set.indicator_of_notMem hx, expA]

/-- `π_D` is symmetric for `⟨B^*, C⟩`. -/
lemma piF1_pair1V_dir [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site NF))
    (B C : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) :
    pair1V S (piF1 hG ΩD B) C = pair1V S B (piF1 hG ΩD C) := by
  rw [pair1V_tr, pair1V_tr]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ bondsOf ΩD μ
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
    rw [← proj_conjTranspose]
    have h := ntr_proj_symm hG (B μ x)ᴴ (C μ x)
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold ntr at h
    exact mul_left_cancel₀ (inv_ne_zero hN) h
  · simp [piF1, Set.indicator_of_notMem hx]
/-- **The hypotheses of `prop:sf-vector` at the concrete operator for a Dirichlet domain `Ω_D` with `Ω_1 ⊂ Ω_D⁻`.** -/
theorem vecHyp_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁)),
      VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ (cDec S N δ0 α₁ η C Ko δ₁)
        (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) ∧
      IsUnit (ckern (piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))) := by
  obtain ⟨c2, Ko, C, hc2, hKo, hC, hQ⟩ := constraintOp_hQ h₀ hh₀ G hGc hN
  obtain ⟨c3, Ko', C', hc3, hKo', hC', hQl⟩ := hQloc_concrete h₀ hh₀ G hGc hN
  refine ⟨min c2 c3, Ko, C, Ko', C', lt_min hc2 hc3, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4
    hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1
    hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  unfold cDec at hc ⊢
  unfold epsQ at hc hc0 ⊢
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hδL : 16 * S.L * δ₁ ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * S.L)).1 hδ₁L
    have e : 16 * S.L * δ₁ = (δ₁ * (128 * S.L)) / 8 := by ring
    rw [e]; linarith
  have hU : IsUnit (ckern (piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))) := by
    obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
      (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL (fun _ => 0) (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _))
      (aa := ((1 : ℝ) : ℂ)) (by simp)
    exact (H.decay_U_comp_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL (fun _ => 0)
      (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _)) (QOpc S X) hQ1 hQ2 hc hc0 (piF1 hG ΩD) (fun A => piF1_idem hG _ A)
      (piF1_expA_dir S hG ΩD) (piF1_pair1V_dir S hG ΩD) 0 0).1
  refine ⟨⟨H, hwide, cfgX_mem_Gc S hXc, hα512, hω, hαZ, hδ₁0, hδ₁L, hδ₁θ, hRMs₁, hRM1₁, hRMF, hRMb, hRMs4, hsmallT,
    hRMθs, hRMθc, hc, by positivity, ?_, ?_⟩, ?_⟩
  · intro ph hph J K v hv hT
    obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
      (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL ph hph (aa := ((1 : ℝ) : ℂ)) (by simp)
    have hdec := H.decay_U_comp_dir hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL ph hph
      (QOpc S X) hQ1 hQ2 hc hc0 (piF1 hG ΩD) (fun A => piF1_idem hG _ A) (piF1_expA_dir S hG ΩD) (piF1_pair1V_dir S hG ΩD) J K
    exact hdec.2 v hv hT
  · intro u x _ z hz
    exact hQl S rfl hRM2 hRM11 H.hRM8 hRMn hn H.hX H.hα0 (hαc.le.trans (min_le_right _ _))
      (hKαc'.trans (min_le_right _ _)) hε' hG (aa := ((1 : ℝ) : ℂ)) (by simp) u x z hz
  · exact hU

end SFBounds
end CoreLean

end
