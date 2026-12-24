module

public import CoreLean.TW24
public import CoreLean.PW4

@[expose] public section

/-! # `lem:divergence-walks`: the identity of the first approximation

BALABAN_CORE.tex, proof of `lem:divergence-walks`, "the identity" (l. 10089–10099), at `Ω_D = 𝕋`. At a configuration
with links in `G^c` where the local vector kernels and the global compressed kernel `ckern(π, Δ_𝖺)` are units,
`πΔ_𝖺G_0 = π - πR_G` (`first_remainder_vec_dirichlet`) and `G = cinv(π, Δ_𝖺)` give `G_0 = G - GR_G`
(`G0_eq_sub`). Applied to `f_𝔰`, `G_0f_𝔰 = Σ_□𝒰_□𝔰` and `R_Gf_𝔰 = Σ_□𝒱_□𝔰 + (A_s - Δ_𝖺)Σ_□𝒰_□𝔰`, and
`A_s - Δ_𝖺 = D(1 - π₀ + P)D^*` agrees with `DPD^*` on the `𝔤`-valued form `Σ_□𝒰_□𝔰` (`D_one_sub_pi_univ`); this is
`eq:divergence-walks` (`divergence_identity`). At the configurations of `WalkConfig` on the torus the links lie in `G^c`
and the global kernel is a unit (`vector_unit_at_config`, from `retained_walk_series_and_holder_bounds`).
* `sum_D`, `HL_zero_of_not_InD`, `restrictBondsL_univ`, `P_G0_univ`, `G0_eq_sub`, `divergence_identity`,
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
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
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

omit [NeZero N] in
/-- The restriction to the bonds of the torus is the identity. -/
lemma restrictBondsL_univ (w : Forms) :
    restrictBondsL (N := N) (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) w = w := by
  funext μ x
  show (bondsOf (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) μ).indicator (w μ) x = w μ x
  rw [Set.indicator_of_mem]
  exact ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- **`πG_0 = G_0`**: the local Green functions take values in the `𝔤`-valued forms on their domains. -/
lemma P_G0_univ (U : Config N (SequenceAverages.N0 S)) (x : Forms) :
    piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
        (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG U) x) =
      WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG U) x := by
  classical
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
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

/-- The unit `𝒱_□𝔰 = (K(h_□) - h_□DP_□D^*)G_□h_□f_𝔰` at `Ω_D = 𝕋`. -/
lemma unitV_apply_eq (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitV (hD := hD) hme heM hG q U s = (((HL (hWDir S hM hR hD q) * Asop S hG U - Asop S hG U * HL (hWDir S hM hR hD q)) -
      HL (hWDir S hM hR hD q) * vectorCubeProjectionPart hM hR hme heM hD hG U q : Module.End ℂ Forms))
        (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s))) := by
  simp only [unitV, LinearMap.comp_apply]
  exact restrictBondsL_univ _

open Classical in
/-- **`eq:divergence-walks`** at `Ω_D = 𝕋`: `Gf_𝔰 = Σ_□𝒰_□𝔰 + GΣ_□𝒱_□𝔰 + G D_𝐔PD^*_𝐔Σ_□𝒰_□𝔰`, the sums over the
cubes of `𝒟`. -/
theorem divergence_identity (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG U q)))
    (hKG : IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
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
    P_G0_univ hM hR hme heM hD hG U
  have key := G0_eq_sub hPP hKG hPG hf' f
  have hGv : ∀ x, Gv x = cinv P Δ x := fun x => rfl
  -- `G_0f_𝔰 = Σ𝒰`
  have hG0 : WalkIdentities.G0 H Gq f = sumU := by
    unfold WalkIdentities.G0
    rw [LinearMap.sum_apply]
    refine (sum_D hM hR hD (fun q => (H q * Gq q * H q) f) fun q hq => ?_).symm.trans ?_
    · exact HL_zero_of_not_InD hM hR hD hq _
    · exact Finset.sum_congr rfl fun q _ => (unitU_apply_eq hM hR hme heM hD hG U q.1 s).symm
  -- `R_Gf_𝔰 = Σ𝒱 + (A_s - Δ_𝖺)Σ𝒰`
  have hRG : WalkIdentities.RG A (A - Δ) Pq H Gq f = sumV + (A - Δ) sumU := by
    have e1 : ∀ q, (WalkIdentities.Wfac A (A - Δ) (Pq q) (H q) * Gq q * H q) f =
        unitV (hD := hD) hme heM hG q U s + (A - Δ) ((H q * Gq q * H q) f) := by
      intro q
      rw [Wfac_split, unitV_apply_eq hM hR hme heM hD hG U q s]
    have hV : sumV = ∑ q, unitV (hD := hD) hme heM hG q U s :=
      sum_D hM hR hD (fun q => unitV (hD := hD) hme heM hG q U s) fun q hq => by
        rw [unitV_apply_eq hM hR hme heM hD hG U q s, HL_zero_of_not_InD hM hR hD hq, map_zero, map_zero]
    unfold WalkIdentities.RG
    rw [LinearMap.sum_apply, ← hG0, hV]
    unfold WalkIdentities.G0
    rw [LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => e1 q
  -- `(A_s - Δ_𝖺)Σ𝒰 = DPD^*Σ𝒰`
  have hDPD : (A - Δ) sumU = DPD sumU := by
    have hw : piF1 hG Set.univ sumU = sumU := by rw [← hG0]; exact hPG f
    have h1 := LinearMap.congr_fun (As_sub_Delta S hG U D) sumU
    rw [h1]
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    have h0 : (1 - piF0 hG D) (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) U sumU) = 0 :=
      D_one_sub_pi_univ S hG U hU _ hw
    rw [h0, zero_add]
    rfl
  rw [hGv, hGv, hGv, ← hDPD, add_assoc, ← map_add, ← hRG, ← hG0, key]
  abel

end Identity

/-- **The links and the global compressed kernel at the configurations of `WalkConfig` on the torus**: from
`retained_walk_series_and_holder_bounds` at `e^{i truncD A}U₀ = 𝐔` (`walkConfig_eq`). -/
theorem vector_unit_at_config (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w : ℝ, 0 < a_w ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (_hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S Set.univ a_w U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
          (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
            (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  obtain ⟨m₀, e₀, m_w, hm₀, hmw, a_w, δ_sf, B_sf, C_w, B_G₀, ha_w, h1, h2, h3, h4, h5, h6, h7, hRet0⟩ :=
    retained_walk_series_and_holder_bounds (N := N) R G hGc hG hconn (Cn := 1) (a_sf := 1) (δ_base := 1)
      (B_base := 0) one_pos one_pos one_pos
  obtain ⟨Bsf₀, Bsf_β, B_G, h8, h9, h10, hRet1⟩ := hRet0 0 le_rfl one_pos
  obtain ⟨B'sf₀, B'sf_β, B'_G₀, B'_G, h11, h12, h13, h14, hRet⟩ := hRet1 1 one_pos le_rfl
  refine ⟨m₀, e₀, m_w, hm₀, hmw, a_w, ha_w, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmwM hRe hnn hRM hD U hU
  obtain ⟨U₀, α₀, A, α₁, hα₀, hGU, hReg, hAG, hα₁, hRC, hUA, hsmall⟩ := hU
  have h := hRet S hSL hM hR hme heM hT he hm he₀ hmwM hRe hnn hRM hD (wideDom_univ S) U₀ α₀ hα₀ hGU hReg A hAG α₁
    hα₁ hRC U hUA hsmall
  rw [walkConfig_eq S U U₀ A hUA] at h
  obtain ⟨hSer, -, -, -, -, -, -, -, -, -, hVc, -⟩ := h
  exact ⟨hVc, hSer.units.2.2⟩

end CoreLean.WalkFamilies

end
