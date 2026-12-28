module

public import CoreLean.WalkLocalTransports
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the quadratic coefficient `𝖢^{(2)}` at configurations small on a cube

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10429): the second bound of
`eq:average-kernels` at the pairs of `𝔔_u`, as in the proof of `lem:local-units`(ii). `C2_cone_local`: `𝖢^{(2)}(·,·)(c)`
reads the configuration on the cone of the bond `c` only (`retained_pair_Bseq_local`); `C2_small_le`: the bound of
`𝖢^{(2)}(𝐔)(e_{(x,i)}Z, A)(c)` at `𝐔 = e^{iB}U₀` on a set `Q` containing the region of `c`, with `SmallWith` on `Q`.
* `remMap_cone_local`, `C2_cone_local`, `C2_small_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- **`A ↦ B^{(j)}(c)` is local**: it depends on the configuration on the cone of `c` only. -/
lemma remMap_cone_local (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U V : Config N (SequenceAverages.N0 S))
    (c : LBond S)
    (hcone : SFLocality.ConeB (hS S) S.mT S.k (fun μ z => U μ z = V μ z) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    remMap S (fun _ => True) logM U c = remMap S (fun _ => True) logM V c := by
  funext A'
  exact WalkLocal.retained_pair_Bseq_local (S := S) U V (aC S • A') hn c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) hcone

omit [NeZero N] in
/-- **`𝖢^{(2)}(·,·)(c)` is local**: it depends on the configuration on the cone of `c` only. -/
lemma C2_cone_local (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U V : Config N (SequenceAverages.N0 S))
    (c : LBond S)
    (hcone : SFLocality.ConeB (hS S) S.mT S.k (fun μ z => U μ z = V μ z) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A B : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.C2 S (fun _ => True) logM U A B c = PairConcrete.C2 S (fun _ => True) logM V A B c := by
  have hr := remMap_cone_local hn U V c hcone
  show (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM U c)) 0 A B =
    (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V c)) 0 A B
  rw [hr]

open WalkLocal RetainedUnit WalkLocalTransports SFBounds LatticePaths BoxGeometry RelativeAverage
  AxialStraightLattice BlockFormDirichlet.LayerBump AxialReference SFCov in
/-- **The quadratic coefficient at a configuration small on `Q`** (the second bound of `eq:average-kernels`,
`C2_single_le_of_small_level_data`, at the levels of `e^{iB}U_g` which `admissiblePair_order_levels` describes; `𝖢^{(2)}`
reads the configuration on the cone of the bond only, `C2_cone_local`): at a layer bond `c` of the scale `n ≤ j + 1` whose
region of the level `0` lies in `Q`, at `𝐔 = e^{iB}U₀` on `Q` with `SmallWith G S j Q U₀ B α α₁`,
`‖𝖢^{(2)}(𝐔)(e_{(x,i)}Z, A)(c)‖ ≤ K a_c(a₀/a_c)⁴‖Z‖m` when `(x, i)` is in the support of `c`, and `0` otherwise,
for `|A| ≤ m` on that support. -/
theorem C2_small_le (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
      SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ cb : LBond S, cb.scale ≤ j + 1 →
      (∀ x, Rg (hS S) cb.scale cb.1.2.2 0 x → img (hS S) (layerChartBase S cb 0) 0 x ∈ Q) →
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U cb) 0 ∧
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
        (Z : Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
        (∀ b ∈ layerAverageSupport S cb, ‖A b.2 b.1‖ ≤ m) →
        ‖PairConcrete.C2 S (fun _ => True) logM U (SFBounds.sgl S i x Z) A cb‖ ≤
          if (x, i) ∈ layerAverageSupport S cb
          then K * cb.ac * ((a0 S) ^ 4 / cb.ac ^ 4) * ‖Z‖ * m else 0 := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := RetainedAdmissiblePair.admissiblePair_order_levels G hGc h hh
  obtain ⟨δ2, K, hδ2, hK, hC2b⟩ := C2_single_le_of_small_level_data_uniform (N := N) h hh
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  set Kc : ℝ := 4 * (2 * C₂ + 5) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨min (min (δ / (10 * Lr ^ 2)) (δ / Lr ^ 2)) (min (1 / 512) (δ2 / ((20 + Kc) * Lr ^ 2))),
    K, lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity)), hK, ?_⟩
  intro S hSh hn j Q U0 B α α₁ hα hα₁ hc hSW U hU cb hnj hQ
  subst hSh
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, ← L_eq S]
  have hLS0 : ((2 * hS S + 1 : ℕ) : ℝ) = (S.L : ℝ) := by rw [← L_eq S]
  have hL2 : (1 : ℝ) ≤ Lr ^ 2 := one_le_pow₀ hL1
  have hL20 : (0 : ℝ) < Lr ^ 2 := by positivity
  have hc1 : 10 * (Lr ^ 2 * α) ≤ δ := by
    have := hc.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hc2 : Lr ^ 2 * α₁ ≤ δ := by
    have := hc.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hL20] at this; nlinarith
  have hc3 : α ≤ 1 / 512 := by
    have := hc.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hc4 : (20 + Kc) * (Lr ^ 2 * (α + α₁)) ≤ δ2 := by
    have := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  set n := cb.scale with hn_def
  set μ := cb.1.2.2 with hμ
  have hnk : n ≤ S.k := cb.property.1
  set c0 := c0Of S (initialFine_inLat S cb) with hc0
  set base := layerChartBase S cb with hbase
  have hb0 : ∀ (x' : Fin 4 → ℤ) (ρ : Fin 4),
      img (hS S) (base 0) 0 (x' + Pi.single ρ 1) = img (hS S) (base 0) 0 x' + unit _ ρ := by
    intro x' ρ
    have hq : ∀ z : Fin 4 → ℤ, qt (hS S) 0 z = z := fun z => by funext σ; simp [qt]
    simp only [img, hq]
    have := ofs_add_single (base 0) x' ρ 1
    rwa [one_smul] at this
  have hb0' : ∀ (x' : Fin 4 → ℤ) (ρ : Fin 4), img (hS S) (base 0) 0 (x' + Lz (hS S) ^ 0 • Pi.single ρ 1) =
      img (hS S) (base 0) 0 x' + unit _ ρ := by
    intro x' ρ
    rw [pow_zero, one_smul]
    exact hb0 x' ρ
  -- the levels of the continued configuration `W = e^{iB}U_g`
  obtain ⟨Ug, hUg, hUgQ⟩ := smallWith_gField hSW
  have hPW := plaqWith_of_small G hnj hSW hα hα₁ hc3 hUgQ
  rw [← hLS] at hPW
  have hO := hOrd S rfl Ug hUg n hnk μ c0 (10 * (Lr ^ 2 * α)) (Lr ^ 2 * α₁) 0
    (fun l _ => hn l) (by positivity) hc1 (by positivity) hc2 le_rfl hδ.le
    (fun μ' ν' x' _ h0 h1 h2 h3 => by
      have e3 : img (hS S) (base 0) 0 (x' + Pi.single μ' 1 + Pi.single ν' 1) =
          img (hS S) (base 0) 0 x' + unit _ μ' + unit _ ν' := by rw [hb0, hb0]
      have q1 : img (hS S) (base 0) 0 x' + unit _ μ' ∈ Q := by rw [← hb0]; exact hQ _ h1
      have q2 : img (hS S) (base 0) 0 x' + unit _ ν' ∈ Q := by rw [← hb0]; exact hQ _ h2
      have q3 : img (hS S) (base 0) 0 x' + unit _ μ' + unit _ ν' ∈ Q := by rw [← e3]; exact hQ _ h3
      rw [hLS0]
      exact hPW.1 μ' ν' _ (hQ x' h0) q1 q2 q3)
    B 0
    (fun ρ x' hx => by
      have q1 : img (hS S) (base 0) 0 x' + unit _ ρ ∈ Q := by rw [← hb0']; exact hQ _ hx.2.2
      have hb := hPW.2.2.1 ρ _ (hQ x' hx.2.1) q1
      rw [hLS0, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by exact_mod_cast S.Lpos) n), mul_comm]
      exact hb)
    (fun ρ x' _ => by simp)
  set W := AverageHolo.moveC Ug B with hW
  have hq : ∀ m : ℕ, ((Lr ^ 2)⁻¹) ^ m ≤ (Lr ^ m)⁻¹ := fun m => by
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))
  have himg : ∀ l x' (w : Site (MultiscaleAverages.nn (hS S) S.mT S.k l)), Lat (Lz (hS S)) l x' →
      w = img (hS S) (base l) l (x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) w) :=
    fun l x' w hx' => by rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), Lat (Lz (hS S)) l x' → Lat (Lz (hS S)) l (x' + Lz (hS S) ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (MultiscaleAverages.nn (hS S) S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img (hS S) (base l) l x') (hS S) w ∨ Bp (img (hS S) (base l) l x') (hS S) κ w) →
      x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) w + Lz (hS S) ^ l • Pi.single ν 1 =
        x' + Lz (hS S) ^ l • rep (img (hS S) (base l) l x') (hS S) (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  set e : ℝ := 20 * (Lr ^ 2 * α) + Kc * (Lr ^ 2 * α₁) with he
  let d : LayerAverageLevelData S W cb e :=
    { reference := fun l => SFBounds.VBchain (hS S) S.mT S.k G Ug l
      relative := fun l => RetainedAdmissiblePair.rawBaseLevelForm S G Ug B l
      curvature := fun l => 2 * (10 * (Lr ^ 2 * α) * ((Lr ^ 2)⁻¹) ^ (n - l))
      size := fun l => Kc * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹
      isGaugeField := fun l => (SFBounds.VBchain_mem _ _ _ G hGc Ug hUg l).gauge
      agrees := fun l hl ν x' hx => (hO.2.2.1 l hl.le ν x' hx).1
      boxBounds := fun l hl ρ x' hx => ⟨fun μ' ν' z hz => hO.1.2.1 l hl ρ x' hx μ' ν' z hz,
        fun ν z hb => by
          have hx'l : Lat (Lz (hS S)) l x' :=
            fun σ => (pow_dvd_pow (Lz (hS S)) (Nat.le_succ l)).trans (hx.1 σ)
          rw [himg l x' z hx'l]
          refine (hO.2.2.1 l hl.le ν _ ⟨hlatv l x' _ hx'l, rg_box hx.2.1 hx.2.2 hb.1, ?_⟩).2.1
          rw [hsucc l x' z ρ ν hb.1]
          exact rg_box hx.2.1 hx.2.2 hb.2⟩
      small := fun l _ => ⟨by positivity, by positivity, by
        have h1 := mul_le_mul_of_nonneg_left (hq (n - l)) (by positivity : (0 : ℝ) ≤ 20 * (Lr ^ 2 * α))
        have h2 : (0 : ℝ) ≤ (Lr ^ (n - l))⁻¹ := by positivity
        show 2 * (10 * (Lr ^ 2 * α) * ((Lr ^ 2)⁻¹) ^ (n - l)) + Kc * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹ ≤
          e * (Lr ^ (n - l))⁻¹
        calc 2 * (10 * (Lr ^ 2 * α) * ((Lr ^ 2)⁻¹) ^ (n - l)) + Kc * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹
            = 20 * (Lr ^ 2 * α) * ((Lr ^ 2)⁻¹) ^ (n - l) + Kc * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹ := by ring
          _ ≤ 20 * (Lr ^ 2 * α) * (Lr ^ (n - l))⁻¹ + Kc * (Lr ^ 2 * α₁) * (Lr ^ (n - l))⁻¹ := by linarith
          _ = e * (Lr ^ (n - l))⁻¹ := by rw [he]; ring⟩ }
  have he0 : 0 ≤ e := by positivity
  have heδ : e ≤ δ2 := by
    have h1 : 0 ≤ Kc * (Lr ^ 2 * α) := mul_nonneg hKc0 (mul_nonneg hL20.le hα)
    have h2 : 0 ≤ 20 * (Lr ^ 2 * α₁) := by positivity
    have h3 : e ≤ (20 + Kc) * (Lr ^ 2 * (α + α₁)) := by rw [he]; nlinarith
    linarith
  obtain ⟨h2W, hbd⟩ := hC2b S rfl W cb hn he0 heδ d
  -- `𝖢^{(2)}` reads the configuration on the cone of the bond
  have hcone := coneB_of_region (hS S) S.mT S.k n hnk hn μ c0 (fun κ z => U κ z = W κ z)
    (fun κ x' _ h1 h2 => by
      have hz := hQ x' h1
      have hz' := hQ _ h2
      rw [hb0'] at hz'
      show U κ (img (hS S) (base 0) 0 x') =
        expU (Complex.I • B κ (img (hS S) (base 0) 0 x')) * Ug κ (img (hS S) (base 0) 0 x')
      rw [hU κ _ hz hz', hUgQ κ _ hz hz']
      rfl)
  have hc := crd_ef S hnk (initialFine_inLat S cb)
  rw [ef_initialFine] at hc
  rw [← hc] at hcone
  refine ⟨by rw [remMap_cone_local hn U W cb hcone]; exact h2W, fun A i x Z m hm hA => ?_⟩
  rw [C2_cone_local hn U W cb hcone]
  exact hbd A i x Z m hm hA

end WalkFamilies
end CoreLean

end
