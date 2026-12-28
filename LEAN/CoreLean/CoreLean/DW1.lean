module

public import CoreLean.WalkIsWide
public import CoreLean.WalkW1Bound
public import CoreLean.WalkAS1
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:divergence-walks`: the identity of the first approximation

BALABAN_CORE.tex, proof of `lem:divergence-walks`, "the identity" (l. 10089–10099), on a wide `Ω_D`. At a configuration
with links in `G^c` where the local vector kernels and the global compressed kernel `ckern(π, Δ_𝖺)` are units,
`πΔ_𝖺G_0 = π - πR_G` (`first_remainder_vec_dirichlet`) and `G = cinv(π, Δ_𝖺)` give `G_0 = G - GR_G`
(`G0_eq_sub`). Applied to `f_𝔰`, `G_0f_𝔰 = Σ_□𝒰_□𝔰` and `πR_Gf_𝔰 = π(Σ_□𝒱_□𝔰 + (A_s - Δ_𝖺)Σ_□𝒰_□𝔰)`, and
`A_s - Δ_𝖺 = D(1 - π₀ + P)D^*` agrees with `DPD^*` on the `𝔤`-valued form `Σ_□𝒰_□𝔰` (`one_sub_piF0_Ds1L`); this is
`eq:divergence-walks` (`divergence_identity`). At the configurations of `WalkConfig` on `Ω_D` the links lie in `G^c`
and the global kernel is a unit (`vector_unit_at_config`, from `retained_walk_series_and_holder_bounds`).
* `sum_D`, `HL_zero_of_not_InD`, `piF1_restrictBondsL`, `one_sub_piF0_Ds1L`, `P_G0`, `G0_eq_sub`, `divergence_identity`,
  `vector_unit_at_config`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Identity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Forms" => Form1 N (SequenceAverages.N0 S)

open Classical in
omit [NeZero N] in
/-- A sum over the cubes of `𝒟` is the sum over all cubes of a function vanishing off `𝒟`. -/
lemma sum_D {E : Type*} [AddCommMonoid E] (F : Cube S hM hR → E)
    (hF : ∀ q, ¬ (toDomainsDirichlet S hM hR hD).InD q → F q = 0) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, F q.1 = ∑ q, F q := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun q => (toDomainsDirichlet S hM hR hD).InD q)
    (fun q => by simp) F]
  exact Finset.sum_filter_of_ne fun q _ hq => by_contra fun h => hq (hF q h)

omit [NeZero N] in
/-- `h_□ = 0` off `𝒟`, on `1`-forms. -/
lemma HL_zero_of_not_InD {q : Cube S hM hR} (hq : ¬ (toDomainsDirichlet S hM hR hD).InD q) (v : Forms) :
    HL (hWDir S hM hR hD q) v = 0 := by
  funext μ x
  show ((hWDir S hM hR hD q x : ℝ) : ℂ) • v μ x = 0
  rw [CoreLean.WalkFamilies.hWDir_eq_zero hD hq x]
  simp

/-- The compression absorbs the restriction to the bonds of `Ω_D`. -/
lemma piF1_restrictBondsL (D : Set (Site (SequenceAverages.N0 S))) (w : Forms) :
    piF1 hG D (restrictBondsL (N := N) D w) = piF1 hG D w := by
  funext μ x
  show (bondsOf D μ).indicator (fun y => piProj hG ((bondsOf D μ).indicator (w μ) y)) x =
    (bondsOf D μ).indicator (fun y => piProj hG (w μ y)) x
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **`(1 - π₀)D^*w = 0`** for a `𝔤`-valued form `w` on the bonds of a set `D`: `D^*w` vanishes at the sites off `D`. -/
lemma one_sub_piF0_Ds1L (D : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (a : ℂ) {w : Forms} (hw : piF1 hG D w = w) :
    (1 - piF0 hG D) (Ds1L a U w) = 0 := by
  have h0 : ∀ μ y, y ∉ bondsOf D μ → w μ y = 0 := fun μ y hy =>
    (congrFun (congrFun hw μ) y).symm.trans (Set.indicator_of_notMem hy fun x => piProj hG (w μ x))
  have h1 : piF1 hG Set.univ w = w := by
    funext μ x
    have h := congrFun (congrFun hw μ) x
    show (bondsOf Set.univ μ).indicator (fun y => piProj hG (w μ y)) x = w μ x
    rw [Set.indicator_of_mem (show x ∈ bondsOf Set.univ μ from ⟨Set.mem_univ _, Set.mem_univ _⟩)]
    by_cases hx : x ∈ bondsOf D μ
    · exact (Set.indicator_of_mem hx fun y => piProj hG (w μ y)).symm.trans h
    · rw [h0 μ x hx, show piProj hG (0 : Mat) = 0 by simpa using proj_smul hG 0 (0 : Mat)]
  have h2 := Ds1L_scale_pi S hG U hU a w
  rw [h1] at h2
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  funext x
  show _ = D.indicator (fun y => piProj hG (Ds1L a U w y)) x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    exact ((Set.indicator_of_mem (Set.mem_univ x) fun y => piProj hG (Ds1L a U w y)).symm.trans (congrFun h2 x)).symm
  · rw [Set.indicator_of_notMem hx]
    show ∑ μ, Dbw a U μ (w μ) x = 0
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Dbw, h0 μ x fun h => hx h.1, h0 μ (x - unit _ μ) fun h => hx (by simpa using h.2)]
    simp [Ad]

/-- **`πG_0 = G_0`**: the local Green functions take values in the `𝔤`-valued forms on their domains. -/
lemma P_G0 (U : Config N (SequenceAverages.N0 S)) (x : Forms) :
    piF1 hG (S.ef ⁻¹' ΩD)
        (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG U) x) =
      WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG U) x := by
  classical
  let D := S.ef ⁻¹' ΩD
  let P : Module.End ℂ Forms := piF1 hG D
  let H : Cube S hM hR → Module.End ℂ Forms := fun q => HL (hWDir S hM hR hD q)
  let Gq := vectorCubeGreen hM hR hme heM hD hG U
  have hH q : P * H q = H q * P := LinearMap.ext (piF1_hmul hG D _)
  have hGq q : P * Gq q = Gq q := by
    let C := scalarCubeDir hM hR hme heM hD q
    let E : Module.End ℂ Forms := piF1 hG C
    let K := vectorCubeOp hM hR hme heM hD hG U q
    let V := cinv E K
    change P * V = V
    have hCD : C ⊆ D := by
      unfold C scalarCubeDir
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.empty_subset _
    obtain ⟨hPE, -⟩ := piF1_nested hG hCD
    have h₁ : E * V = V := LinearMap.ext (P_cinv (T := K) (piF1_idem hG C))
    change P * E = E at hPE
    calc P * V = P * (E * V) := congrArg (P * ·) h₁.symm
      _ = V := by rw [← mul_assoc, hPE, h₁]
  have hPG : P * WalkIdentities.G0 H Gq = WalkIdentities.G0 H Gq := by
    unfold WalkIdentities.G0
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [← mul_assoc, ← mul_assoc, hH, mul_assoc (H q), hGq]
  exact LinearMap.congr_fun hPG x

/-- **`G_0 = G - GR_G`** at a configuration where `πΔ_𝖺G_0 = π - πR_G` and the compressed kernel is a unit. -/
lemma G0_eq_sub {V : Type*} [AddCommGroup V] [Module ℂ V] {P Δ G0 R : Module.End ℂ V}
    (hP : ∀ x, P (P x) = P x) (hK : IsUnit (ckern P Δ)) (hPG : ∀ x, P (G0 x) = G0 x)
    (hf : ∀ x, P (Δ (G0 x)) = P x - P (R x)) (x : V) :
    G0 x = cinv P Δ x - cinv P Δ (R x) := by
  have h1 := cinv_T_P hP hK (G0 x)
  rw [hPG, ← cinv_P hP (Δ (G0 x)), hf, map_sub, cinv_P hP, cinv_P hP] at h1
  exact h1.symm

omit [NeZero N] in
/-- One summand of `R_G` applied to a form: `W_□G_□h_□x = (K(h_□) - h_□DP_□D^*)G_□h_□x + DPD^*h_□G_□h_□x`, with
`DPD^*` standing for `A_s - Δ_𝖺`. -/
lemma Wfac_split {V : Type*} [AddCommGroup V] [Module ℂ V] (A Pp Pq h Gq : Module.End ℂ V) (x : V) :
    (WalkIdentities.Wfac A Pp Pq h * Gq * h) x = ((h * A - A * h) - h * Pq) (Gq (h x)) + Pp ((h * Gq * h) x) := by
  have e : WalkIdentities.Wfac A Pp Pq h * Gq * h = ((h * A - A * h) - h * Pq) * Gq * h + Pp * (h * Gq * h) := by
    unfold WalkIdentities.Wfac
    noncomm_ring
  rw [e]
  rfl

/-- The unit `𝒰_□𝔰 = h_□G_□h_□f_𝔰`. -/
lemma unitU_apply_eq (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitU (hD := hD) hme heM hG q U s = ((HL (hWDir S hM hR hD q) * vectorCubeGreen hM hR hme heM hD hG U q *
      HL (hWDir S hM hR hD q) : Module.End ℂ Forms)) (fSource U s) := by
  simp only [unitU, LinearMap.comp_apply]
  rfl

/-- The unit `𝒱_□𝔰 = 1_{Ω_D}(K(h_□) - h_□DP_□D^*)G_□h_□f_𝔰`. -/
lemma unitV_apply_eq (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitV (hD := hD) hme heM hG q U s = restrictBondsL (S.ef ⁻¹' ΩD)
      (((HL (hWDir S hM hR hD q) * Asop S hG U - Asop S hG U * HL (hWDir S hM hR hD q)) -
        HL (hWDir S hM hR hD q) * vectorCubeProjectionPart hM hR hme heM hD hG U q : Module.End ℂ Forms)
        (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s)))) := by
  simp only [unitV, LinearMap.comp_apply]

open Classical in
/-- **`eq:divergence-walks`** at a wide `Ω_D`: `Gf_𝔰 = Σ_□𝒰_□𝔰 + GΣ_□𝒱_□𝔰 + G D_𝐔PD^*_𝐔Σ_□𝒰_□𝔰`, the sums over the
cubes of `𝒟`. -/
theorem divergence_identity (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG U q)))
    (hKG : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    let D := S.ef ⁻¹' ΩD
    let Gv := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
    let DPD := D0L (PairConcrete.aC S) U ∘ₗ PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D ∘ₗ
      Ds1L (PairConcrete.aC S) U
    let sumU := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, unitU (hD := hD) hme heM hG q.1 U s
    let sumV := ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, unitV (hD := hD) hme heM hG q.1 U s
    Gv (fSource U s) = sumU + Gv sumV + Gv (DPD sumU) := by
  classical
  intro D Gv DPD sumU sumV
  let P : Module.End ℂ Forms := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H : Cube S hM hR → Module.End ℂ Forms := fun q => HL (hWDir S hM hR hD q)
  let Gq := vectorCubeGreen hM hR hme heM hD hG U
  let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
  let f := fSource U s
  have hf := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM2 hRMS hn hRMT hK
  have hf' : ∀ x, P (Δ (WalkIdentities.G0 H Gq x)) = P x - P (WalkIdentities.RG A (A - Δ) Pq H Gq x) :=
    fun x => LinearMap.congr_fun hf x
  have hPP : ∀ x, P (P x) = P x := piF1_idem hG D
  have hPG : ∀ x, P (WalkIdentities.G0 H Gq x) = WalkIdentities.G0 H Gq x :=
    P_G0 hM hR hme heM hD hG U
  have key := G0_eq_sub hPP hKG hPG hf' f
  have hGv : ∀ x, Gv x = cinv P Δ x := fun x => rfl
  -- `G_0f_𝔰 = Σ𝒰`
  have hG0 : WalkIdentities.G0 H Gq f = sumU := by
    unfold WalkIdentities.G0
    rw [LinearMap.sum_apply]
    refine (sum_D hM hR hD (fun q => (H q * Gq q * H q) f) fun q hq => ?_).symm.trans ?_
    · exact HL_zero_of_not_InD hM hR hD hq _
    · exact Finset.sum_congr rfl fun q _ => (unitU_apply_eq hM hR hme heM hD hG U q.1 s).symm
  let V : Cube S hM hR → Forms := fun q => ((H q * A - A * H q) - H q * Pq q) (Gq q (H q f))
  -- `R_Gf_𝔰 = ΣV + (A_s - Δ_𝖺)Σ𝒰` with the forms `V_□` before the restriction, and `πΣV = πΣ𝒱`
  have hRG : WalkIdentities.RG A (A - Δ) Pq H Gq f = ∑ q, V q + (A - Δ) sumU := by
    have e1 : ∀ q, (WalkIdentities.Wfac A (A - Δ) (Pq q) (H q) * Gq q * H q) f =
        V q + (A - Δ) ((H q * Gq q * H q) f) := fun q => Wfac_split _ _ _ _ _ _
    unfold WalkIdentities.RG
    rw [LinearMap.sum_apply, ← hG0]
    unfold WalkIdentities.G0
    rw [LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => e1 q
  have hPV : P (∑ q, V q) = P sumV := by
    have hV : sumV = ∑ q, unitV (hD := hD) hme heM hG q U s :=
      sum_D hM hR hD (fun q => unitV (hD := hD) hme heM hG q U s) fun q hq => by
        rw [unitV_apply_eq hM hR hme heM hD hG U q s, HL_zero_of_not_InD hM hR hD hq, map_zero, map_zero, map_zero]
    rw [hV, map_sum, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [unitV_apply_eq hM hR hme heM hD hG U q s]
      exact (piF1_restrictBondsL hG D (V q)).symm
  -- `(A_s - Δ_𝖺)Σ𝒰 = DPD^*Σ𝒰`
  have hDPD : (A - Δ) sumU = DPD sumU := by
    have hw : piF1 hG D sumU = sumU := by rw [← hG0]; exact hPG f
    have h1 := LinearMap.congr_fun (As_sub_Delta S hG U D) sumU
    rw [h1]
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    have h0 : (1 - piF0 hG D) (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U sumU) = 0 :=
      one_sub_piF0_Ds1L hG D U hU _ hw
    rw [h0, zero_add]
    rfl
  have hSV : cinv P Δ sumV = cinv P Δ (∑ q, V q) := by rw [← cinv_P hPP sumV, ← hPV, cinv_P hPP]
  rw [hGv, hGv, hGv, ← hDPD, hSV, add_assoc, ← map_add, ← hRG, ← hG0, key]
  abel

end Identity

/-- **The links and the global compressed kernel at the configurations of `WalkConfig` on `Ω_D`**: from
`retained_walk_series_and_holder_bounds` at `e^{i truncD A}U₀`, which has the same compressed operator (`DeltaAD_local`). -/
theorem vector_unit_at_config (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w : ℝ, 0 < a_w ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (_hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD a_w U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
          (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (S.ef ⁻¹' ΩD)
            (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  obtain ⟨m₀, e₀, m_w, hm₀, hmw, a_w, δ_sf, B_sf, C_w, B_G₀, ha_w, h1, h2, h3, h4, h5, h6, h7, hRet0⟩ :=
    retained_walk_series_and_holder_bounds (N := N) R G hGc hG hconn (Cn := 1) (a_sf := 1) (δ_base := 1)
      (B_base := 0) one_pos one_pos one_pos
  obtain ⟨Bsf₀, Bsf_β, B_G, h8, h9, h10, hRet1⟩ := hRet0 0 le_rfl one_pos
  obtain ⟨B'sf₀, B'sf_β, B'_G₀, B'_G, h11, h12, h13, h14, hRet⟩ := hRet1 1 one_pos le_rfl
  refine ⟨m₀, e₀, m_w, hm₀, hmw, a_w, ha_w, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmwM hRe hnn hRM ΩD hD hWD U hU
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall, hUc⟩ := hU
  have h := hRet S hSL hM hR hme heM hT he hm he₀ hmwM hRe hnn hRM hD Fact.out U₀ α₀ hα₀ hGU hReg A hAG α₁
    hα₁ hRC U hUA hsmall
  obtain ⟨hSer, -⟩ := h
  have hW : SFBounds.WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    calc 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * 1 := by linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by gcongr; linarith
      _ ≤ _ := hRM
  -- the compressed operator reads the configuration on the bonds of the sites near `Ω_D` only
  have hUV := walkConfig_near S U U₀ A hUA
  have hUD := fun i x (hx : x ∈ S.ef ⁻¹' ΩD) (_ : x + unit _ i ∈ S.ef ⁻¹' ΩD) => hUV i x (mem_nearD_of_mem hx)
  refine ⟨hUc, ?_⟩
  unfold ckern
  rw [DeltaAD_local hG hUV (Qpseq_local' hRM2 hnn (fun x hx => (hW.hwide x hx).1) hW hUD)
    (Qseq_local' hRM2 hnn (fun x hx => (hW.hwide x hx).1) hW hUD) 1 _]
  exact hSer.units.2.2

end CoreLean.WalkFamilies

end
