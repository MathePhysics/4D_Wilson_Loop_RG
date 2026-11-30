/-
`thm:small-field`(v) for the operator `G` (`(viii)`, `m = 4`): the Hölder bounds `eq:propagator-holder` of `ζ∇GJ` and
`ζGD^*_𝐔K` and `eq:propagator-second-holder` of `ζ∇GD^*_𝐔K`, componentwise, in the fine model from `VecHyp`
(`VecHyp.holder_grad_K`, `VecHyp.holder_Dstar_K`, `VecHyp.holder_second_K`), transported to the concrete operator
`G = a₀²cinv π₁T(𝐔)` by `Gs_decay` (`Gs_holder_transfer`, `Gs_holder_transfer_val`), and on the torus
(`Gs_holder_torus`).
-/
import CoreLean.SFHolderSecond
import CoreLean.SFVectorTorus

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal SequenceOperators
  CompressedInverse LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- `‖ζ·cw‖^{(k)}_β ≤ |c|‖ζw‖^{(k)}_β` at the trivial transports. -/
lemma holderNorm_smul_c {L k : ℕ} {β : ℝ} (c : ℂ) (ζ : Site NF → ℝ) (w : Site NF → Mat) :
    Transports.holderNorm L k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (c • w x)) ≤
      ‖c‖ * Transports.holderNorm L k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) := by
  have h0 : 0 ≤ ‖c‖ * Transports.holderNorm L k SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) := by
    have := Transports.holderNorm_nonneg (L := L) (j := k) (U := (SmallPlaquettes.triv : Config N NF)) (β := β)
      (f := fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x)
    positivity
  rw [Transports.holderNorm_le_iff h0]
  intro i x x' γ hne hd hγ
  have hle := Transports.le_holderNorm (f := fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • w x) (U := SmallPlaquettes.triv)
    (L := L) (j := k) (β := β) i hne hd hγ
  rw [hol_triv, Ad_one] at hle ⊢
  have e : ((ζ x' : ℝ) : ℂ) • (c • w x') - ((ζ x : ℝ) : ℂ) • (c • w x) =
      c • (((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x) := by module
  rw [e, norm_smul]
  calc ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * (‖c‖ * ‖((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x‖)
      = ‖c‖ * (((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) *
        ‖((ζ x' : ℝ) : ℂ) • w x' - ((ζ x : ℝ) : ℂ) • w x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- The number `K₂` of `eq:propagator-second-holder` for `G` (`m = 4`), at the constants `C_*`, `C_𝒩`. -/
def K2g (S : SeqDom) (δ Cs CN α₁ β : ℝ) : ℝ :=
  (2 + 2 * S.L) * ((3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ Cs +
      24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ Cs CN) * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * (16 * (S.L : ℝ) ^ 3 * Cs) +
    8 * Ksfb CN (min β (1 / 2)) * S.L * Real.exp S.L * Real.exp (8 * S.L * δ)) +
  (Ksfb CN β * CTh S δ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ Cs CN *
      Real.exp (8 * S.L * δ)) * (16 * (S.L : ℝ) ^ 3 * Cs) +
  8 * Ksfb CN β * (S.L : ℝ) ^ 2 * Real.exp S.L

namespace VecHyp

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X W QOp α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-holder` for `∇G`** in the fine model, componentwise: for `J` supported in `Δ̃(y')` with
`|J| ≤ F`, `‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_h·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F`. -/
theorem holder_grad_K {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat} {F : ℝ}
    (hF : 0 ≤ F) (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Kh S N δ₁ (CsV S N δ0 α₁ c) CN α₁ β * (16 * (S.L : ℝ) ^ 4 * CsV S N δ0 α₁ c * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))) := by
  have Hb := V.sfbHyp hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  have hgrad := Hb.holder_grad (fun k μ x => V.proj_zero') hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hgrad.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' F 0 = 16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Kh S N δ₁ Cs CN α₁ β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
      have hKb2 : 0 ≤ Ksfb CN (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      unfold Cd; positivity
    unfold Kh; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Cs * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  calc _ = Kh S N δ₁ Cs CN α₁ β * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))) := by
        unfold Kh; ring
    _ ≤ Kh S N δ₁ Cs CN α₁ β *
        (16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F) :=
        mul_le_mul_of_nonneg_left key hKh

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-holder` for `GD^*_𝐔`** in the fine model, componentwise: for `K` supported in `Δ̃(y')` with
`|K_μ| ≤ Γ`, `‖ζv_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δ₁d(y, y')}Γ`. -/
theorem holder_Dstar_K {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}
    (hΓ : 0 ≤ Γ) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Kv S N δ₁ (CsV S N δ0 α₁ c) CN β * (16 * (S.L : ℝ) ^ 3 * CsV S N δ0 α₁ c) * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ)) := by
  have Hb := V.sfbHyp hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hval := Hb.holder_val hβ0 hβ1 k0 ζ hZβ hZi hζs hζb hζm hjk
  refine hval.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp2 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  have hKv : 0 ≤ Kv S N δ₁ Cs CN β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN V.H.hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    unfold Kv; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  calc _ = Kv S N δ₁ Cs CN β * (((S.L : ℝ) ^ jj y)⁻¹ * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))) := by
        unfold Kv; ring
    _ ≤ Kv S N δ₁ Cs CN β *
        (16 * (S.L : ℝ) ^ 3 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ) :=
        mul_le_mul_of_nonneg_left key hKv
    _ = _ := by ring

set_option maxHeartbeats 3200000 in
/-- **`eq:propagator-second-holder` for `∇GD^*_𝐔`** in the fine model, componentwise: for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β` and the scale `j'`,
`‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem holder_second_K {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat}
    {Γ Λm : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ c) CN α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          (Λm + Γ)))) := by
  have Hb := V.sfbHyp hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have hsec := Hb.holder_second hβ0 hβ1 hΛm hgm k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hsec.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp0 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
    positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE70 : 0 ≤ E7 := (Real.exp_pos _).le
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN
  set A2 := Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
    Real.exp (8 * S.L * δ₁)
  set Kb' := Ksfb CN (min β (1 / 2))
  set Kb := Ksfb CN β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hkey : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by
    have h1 : Mt = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
        Real.exp (-(δ₁ * S.dF y y'))) := by simp only [Mt, hE]; ring
    rw [h1]
    calc 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ₁ * S.dF y y')))
        ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = 16 * (S.L : ℝ) ^ 3 * Cs * (Γ * E7) := by ring
      _ ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by gcongr; linarith
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul (by linarith) hE7 hE0 (by positivity)
      _ = _ := by ring
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) := by positivity
  have hc2 : 0 ≤ 4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) := by positivity
  have hc3 : 0 ≤ 4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
  have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
  calc _ = Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) * Mt +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
        simp only [Mt]; push_cast; ring
    _ ≤ Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) *
            (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7))) := by gcongr
    _ = _ := by simp only [K2g, A1, A2, Kb, Kb']; ring

end VecHyp

/-- **The transfer of a Hölder bound of `∇v` to the concrete `G`**: if every solution `v` of the projected
equation `π₁T(𝐔)v = π₁(J + D^*_𝐔K)` satisfies `‖ζD_{𝐔,ν}v_{k₀}‖_β ≤ B` (differences at the spacing `1`), then
`‖ζD_{𝐔,ν}(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀B` with the forward difference at the spacing `a₀`. -/
theorem Gs_holder_transfer [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (piF1 hG Set.univ) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 ν : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (T v) = piF1 hG Set.univ (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (v k0) x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) z, Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f z => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
    (J + DsU S X K)
  have e : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0) x :=
    fun x => by
    have e1 : Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν (Gv k0) x := by rw [Dfw_scale]; rfl
    rw [e1, Pi.smul_apply, hD, smul_smul]
    congr 1; field_simp
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key ha0.le

/-- **The transfer of a Hölder bound of `v` to the concrete `G`**: `‖ζ(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀²B`. -/
theorem Gs_holder_transfer_val [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (piF1 hG Set.univ) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (T v) = piF1 hG Set.univ (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (J + DsU S X K) k0 x) ≤ SequenceAverages.a0 S ^ 2 * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v k0 x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
    (J + DsU S X K)
  have ha2 : ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) ≠ 0 := pow_ne_zero 2 ha
  have e : ∀ x, Gv k0 x = ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) •
      ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0 x) := fun x => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_smul, mul_inv_cancel₀ ha2, one_smul]
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key (by positivity)


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(v) for `G`, on the torus** (`(viii)`, componentwise): with the hypotheses of
`Gs_bounds_torus`, for `ζ` supported in `Δ̃(y)` with the norms `Z_β`, `Z_∞` at the scale `j` and `0 < β < 1`,
`‖ζD_{𝐔,ν}(GJ)_{k₀}‖_β ≤ a₀(a_k/a_j)^β(Z_β + Z_∞)K_h·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F` for `J` supported in `Δ̃(y')`
with `|J| ≤ F`; `‖ζ(GD^*_𝐔K)_{k₀}‖_β ≤ a₀²(a_k/a_j)^β(Z_β + Z_∞)K_v·16L³C_*a_je^{-(7/8)δ₁d(y, y')}Γ` and
`‖ζD_{𝐔,ν}(GD^*_𝐔K)_{k₀}‖_β ≤ a₀(a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)` for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'` (`D^*_𝐔` at the spacing `1`, the
forward differences at the spacing `a₀`; `C_* = CsV`, `C_𝒩 = 864√8NL⁸`). -/
theorem Gs_holder_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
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
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X 0) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kh S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) * (S.L : ℝ) ^ jj y *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))))) ∧
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ : ℝ}, 0 ≤ Γ →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X K) k0 x) ≤
          SequenceAverages.a0 S ^ 2 * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Kv S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) β * (16 * (S.L : ℝ) ^ 3 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁))) * (S.L : ℝ) ^ jj y *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * Γ)))) ∧
      (∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) →
        ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X K) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  refine ⟨fun {y y'} hy' {J F} hF hJs hJb {β} hβ0 hβ1 k0 ν ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_,
    fun {y y'} hy' {K Γ} hΓ hKs hKb {β} hβ0 hβ1 k0 ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_,
    fun {y y'} hy' {K Γ Λm} hΓ hΛm hKs hKb {β} hβ0 hβ1 hmod k0 ν ζ {Zβ Zi} hZβ hZi hζs hζb hζm => ?_⟩
  · exact Gs_holder_transfer S hU ha hGs J 0 k0 ν ζ (fun v hv hT =>
      V.holder_grad_K hy' hF hJs hJb hv hT hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))
  · exact Gs_holder_transfer_val S hU ha hGs 0 K k0 ζ (fun v hv hT =>
      V.holder_Dstar_K hy' hΓ hKs hKb hv hT hβ0 hβ1 k0 ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))
  · exact Gs_holder_transfer S hU ha hGs 0 K k0 ν ζ (fun v hv hT =>
      V.holder_second_K hy' hΓ hΛm hKs hKb hv hT hβ0 hβ1 hmod k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))


set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-second` for `G` at the concrete operator**: for `K` supported in `Δ̃(y')` with `|K_μ| ≤ Γ` and
the modulus `Λ_m` of its components at the exponent `β ≤ 1/2` and the scale `j'`, and `z ∈ Δ(y)`,
`|D_{𝐔,ν}G D^*_𝐔K(z)| ≤ a₀C₂ₙe^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)` (`D^*_𝐔` at the spacing `1`, `D_{𝐔,ν}` at `a₀`). -/
theorem Gs_second_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' z : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hz : z ∈ Blk S.toDomSeq (jj y) y) {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ)
    (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4) :
    √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (0 + DsU S X K) k) z) ≤
      SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
        Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)) := by
  have ha0 := SequenceAverages.a0_pos S
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have key := Gs_decay S hG X _ ha hGs 0 K
    (fun v => √(nsq fun k => Dfw 1 (cfgX X) ν (v k) z) ≤ SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
      Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ))
    ⟨hU, fun v hv hT => (V.sfbHyp hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv
      hT).second rfl hβ0 hβ1 hΛm hgm hy hz ν⟩
  have hD : ∀ (a : ℂ) (f : Site NF → Mat), Dfw 1 (cfgX X) ν (a • f) z = a • Dfw 1 (cfgX X) ν f z := fun a f => by
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [Pi.smul_apply] at key
  simp only [hD] at key
  rw [sqrt_nsq_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le,
    inv_mul_le_iff₀ (by positivity)] at key
  have e : ∀ k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (0 + DsU S X K) k) z = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dfw 1 (cfgX X) ν
      (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (0 + DsU S X K) k) z := fun k => by rw [Dfw_scale]; rfl
  simp only [e]
  rw [sqrt_nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  calc (SequenceAverages.a0 S)⁻¹ * √(nsq fun k => Dfw 1 (cfgX X) ν
        (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (0 + DsU S X K) k) z)
      ≤ (SequenceAverages.a0 S)⁻¹ * (SequenceAverages.a0 S ^ 2 * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ c) CN α₁ β *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp


/-- **`thm:small-field`(v), `eq:propagator-second` for `G`, on the torus**: with the hypotheses of `Gs_bounds_torus`,
for `K` supported in `Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β ≤ 1/2` and
the scale `j'`, and `z ∈ Δ(y)`, `|D_{𝐔,ν}GD^*_𝐔K(z)| ≤ a₀C₂ₙe^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem Gs_second_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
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
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' z : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq → z ∈ Blk S.toDomSeq (jj y) y →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm β : ℝ}, 0 ≤ Γ → 0 ≤ Λm → 0 < β → β ≤ 1 / 2 →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) → ∀ ν : Fin 4,
        √(nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X K) k) z) ≤
          SequenceAverages.a0 S * (SFBHyp.C2nd S N 4 δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
            Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _ _} hy hy' hz {_ _ _ _} hΓ hΛm hβ0 hβ1 hKs hKb hmod ν =>
    Gs_second_of S V hU ha hGs hy hy' hz hΓ hΛm hβ0 hβ1 hKs hKb hmod ν

end SFBounds
end CoreLean

end
