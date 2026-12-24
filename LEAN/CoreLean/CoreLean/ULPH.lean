module

public import CoreLean.ULPG
public import CoreLean.WalkParameterBridge
public import CoreLean.WalkExpansionParameters
public import CoreLean.KindSeminorm
public import CoreLean.DataKindBlockNorm

@[expose] public section

/-!
# `lem:unit-localised-positivity`(ii): the operators with parameters

The tools of part (ii):
* `summable_clm_of_apply`: on spaces of finite dimension, a family of operators whose values at every vector are summable
  is summable, so that the operator with parameters `Σ_ιs_ι𝒦_ι` of a family of data is an operator;
* `pathCost_ge`, `dist_ge_of_cube`: `d_ω(y, y') ≥ d(y, z_l) + d(z_l, y')` for some point `z_l` of every enlarged cube
  `□̃_l^{r_l+9}` of the walk, so that the lower bounds of the distances to such a cube add up;
* `walkParam_eq_one`: the parameter of a walk which meets no cube of `σ₀` is the empty product `1`;
* `partial_entry_coef`: the entries of a partial sum `Σ_{ι ∈ J}a_ι𝒦_ι` with coefficients, from a bound `b_ιX₀` of the
  entries of the terms with a key at `c₋` (as `partial_entry_gen`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds

/-- **A pointwise summable family of operators between spaces of finite dimension is summable.** -/
lemma summable_clm_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {I : Type*} (T : I → E →L[ℂ] F)
    (h : ∀ f, Summable fun ι => T ι f) : Summable T := by
  set bs := Module.finBasis ℂ E
  let e₀ : (E →L[ℂ] F) ≃ₗ[ℂ] (Fin (Module.finrank ℂ E) → F) :=
    LinearMap.toContinuousLinearMap.symm.trans (bs.constr ℂ).symm
  let e : (E →L[ℂ] F) ≃L[ℂ] (Fin (Module.finrank ℂ E) → F) := e₀.toContinuousLinearEquiv
  have he : ∀ A : E →L[ℂ] F, e A = fun i => A (bs i) := fun A => by
    funext i
    simp [e, e₀, Module.Basis.constr_symm_apply]
  refine e.summable.1 ?_
  have : (fun ι => e (T ι)) = fun ι => fun i => T ι (bs i) := funext fun ι => he (T ι)
  simp only [this]
  exact Pi.summable.2 fun i => h (bs i)

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit hM hR in
/-- The length of a path through `z_l` is at least `d(y, z_l) + d(z_l, y')`. -/
lemma pathCost_ge (y y' : Fine) {n l : ℕ} (hl : l < n) (z : ℕ → Fine) :
    S.dF y (z l) + S.dF (z l) y' ≤ pathCost (S := S) y y' n z := by
  unfold pathCost
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = l + m := ⟨n - 1 - l, by omega⟩
  rw [hm, Finset.sum_range_add]
  have h1 := S.dF_triangle y (z 0) (z l)
  have h2 := dF_chain (S := S) z l
  have h3 := S.dF_triangle (z l) (z (l + m)) y'
  have h4 := dF_chain (S := S) (fun k => z (l + k)) m
  simp only [add_zero, ← add_assoc] at h4
  linarith

/-- **`d_ω(y, y') ≥ A + B`** if `A ≤ d(y, z)` and `B ≤ d(z, y')` at every point `z` of one enlarged cube
`□̃_l^{r_l+9}` of the walk. -/
lemma dist_ge_of_cube (ω : RWalk hD RW) {cb : Cube S hM hR × ℕ} (hcb : cb ∈ ω.cubes) (y y' : Fine) {A B : ℝ}
    (hz : ∀ z ∈ enl cb.1 (cb.2 + 9), A ≤ S.dF y z ∧ B ≤ S.dF z y') : A + B ≤ ω.dist y y' := by
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcb
  rw [ω.dist_eq]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro d ⟨z, hz', rfl⟩
  have h := hz (z l) (hz' l hl)
  exact (add_le_add h.1 h.2).trans (pathCost_ge y y' hl z)

/-- **The parameter of a walk which meets no cube of `σ₀` is `1`.** -/
lemma walkParam_eq_one {m n : ℕ} {Yc : Set Torus} {s : Torus → ℂ} {ω : RWalk hD RW}
    (h : meetCells (S := S) m n Yc ω = ∅) : walkParam (S := S) m n Yc s ω = 1 := by
  show ∏ᶠ c ∈ meetCells (S := S) m n Yc ω, s c = 1
  rw [h]; exact finprod_mem_empty

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The entries of a partial sum with coefficients**: if the terms with `a_ι ≠ 0` are defined and those with a
key at `c₋` have `|a_ι|‖𝒦_ι[c, c']Z‖ ≤ b_ιX₀`, the series of the entries converges and its sum is at most
`N_𝒟BX₀`. -/
theorem partial_entry_coef (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (a : I → ℂ) (J : Set I) (Φ : Quad S N)
    (hΦ : ∀ ι ∈ J, a ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (hterm : ∀ ι ∈ J, a ι ≠ 0 → (ω ι).key ∈ pointKeys hD (cm c) → ‖a ι‖ * ‖entry (K ι Φ) c c' Z‖ ≤ b ι * X0) :
    Summable (fun ι : J => a ι.1 • entry (K ι.1 Φ) c c' Z) ∧
      ‖∑' ι : J, a ι.1 • entry (K ι.1 Φ) c c' Z‖ ≤ countND RW * B * X0 := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  set PK := pointKeys hD (RW := RW) (cm c) with hPK
  have hterm' : ∀ ι : J, ‖a ι.1 • entry (K ι.1 Φ) c c' Z‖ ≤ (if (ω ι.1).key ∈ PK then b ι.1 else 0) * X0 := by
    intro ι
    rw [norm_smul]
    by_cases ha : a ι.1 = 0
    · rw [ha, norm_zero, zero_mul]
      exact mul_nonneg (by split_ifs; exacts [hK.b_nonneg _, le_rfl]) hX0
    by_cases hk : (ω ι.1).key ∈ PK
    · simp only [hk, ↓reduceIte]; exact hterm ι.1 ι.2 ha hk
    · simp only [hk, ↓reduceIte, zero_mul]
      have hnot : cm c ∉ enl (ω ι.1).first.1 ((ω ι.1).first.2 + 4) := fun h =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω ι.1).mem _ (ω ι.1).first_mem).1, h⟩)
      rw [entry_eq_zero_of_first hRM hK ι.1 Φ (hΦ ι.1 ι.2 ha) c c' Z hnot, norm_zero, mul_zero]
  have hsumb : Summable fun ι : J => b ι.1 := (b_summable hK).subtype (· ∈ J)
  have hind : Summable fun ι : J => (if (ω ι.1).key ∈ PK then b ι.1 else 0) :=
    Summable.of_nonneg_of_le (fun ι => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun ι => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun ι : J => ‖a ι.1 • entry (K ι.1 Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun ι => norm_nonneg _) hterm' (hind.mul_right X0)
  have hindle : ∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    have h := sum_point_le (hD := hD) hK hsep hB (cm c) ((u.filter fun ι : J => (ω ι.1).key ∈ PK).map
      (Function.Embedding.subtype _)) (by
        intro ι hι
        obtain ⟨ι', hι', rfl⟩ := Finset.mem_map.mp hι
        exact (Finset.mem_filter.mp hι').2)
    rwa [Finset.sum_map] at h
  refine ⟨hnorms.of_norm, ?_⟩
  calc ‖∑' ι : J, a ι.1 • entry (K ι.1 Φ) c c' Z‖ ≤ ∑' ι : J, ‖a ι.1 • entry (K ι.1 Φ) c c' Z‖ :=
        norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0) * X0 := hnorms.tsum_le_tsum hterm' (hind.mul_right X0)
    _ = (∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX0

/-- **The operator with parameters of a family of data, split at the walks which meet no cube of `σ₀`**: at a
quadruple at which `K(s)` is defined, the family `s_ι𝒦_ι` is summable as a family of operators, `K(s)f` is the value of
its sum, and its sum is the sum of the terms of the set `J` of the indices whose walks meet no cube of `σ₀`, at which
`s_ι = 1`, and of the terms with `s_ι` outside `J`. -/
theorem param_parts (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {m n : ℕ} {Yc : Set Torus} {s : Torus → ℂ}
    {κp : ℝ} (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined (S := S) m n Yc 𝔔 ω s Y Φ) :
    let J : Set I := {ι | meetCells (S := S) m n Yc (ω ι) = ∅}
    Summable (fun ι => walkParam (S := S) m n Yc s (ω ι) • K ι Φ) ∧
    (∀ f, opParam (S := S) m n Yc ω K s Φ f = (∑' ι, walkParam (S := S) m n Yc s (ω ι) • K ι Φ) f) ∧
    Summable (fun ι : J => K ι.1 Φ) ∧
    Summable (fun ι : (Jᶜ : Set I) => walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ) ∧
    ∑' ι, walkParam (S := S) m n Yc s (ω ι) • K ι Φ =
      ∑' ι : J, K ι.1 Φ + ∑' ι : (Jᶜ : Set I), walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ := by
  intro J
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hpt := (param_block_bound hsep hK (dataKind_isBlockNorm (N := N) S hRM) (dataKind_isBlockNorm (N := N) S hRM)
    dataKind_isSeminormKind dataKind_isSeminormKind hδ hpw hdef).1
  have hs : Summable fun ι => walkParam (S := S) m n Yc s (ω ι) • K ι Φ := summable_clm_of_apply _ hpt
  have hone : ∀ ι : J, walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ = K ι.1 Φ := fun ι => by
    rw [walkParam_eq_one ι.2, one_smul]
  have hsJ : Summable fun ι : J => K ι.1 Φ := by
    have := hs.subtype (fun ι => ι ∈ J)
    simpa only [Function.comp_def, hone] using this
  refine ⟨hs, fun f => by
    unfold opParam; rw [clm_tsum_apply hs]; simp only [smul_apply], hsJ, hs.subtype _, ?_⟩
  rw [← hs.tsum_subtype_add_tsum_subtype_compl J]
  congr 1
  exact tsum_congr hone

/-- **The entries of the terms with parameters outside `J`**: if `d_ω(c₋, c'₋) ≥ 2E` for the walks which meet a cube
of `σ₀`, and `0 < δ_I ≤ δ`, then `|(Σ_{ι ∉ J}s_ι𝒦_ι)[c, c']Z| ≤ N_𝒟Be^{16κ₁}e^{-δ_IE/2}e^{-δ_Id(c₋, c'₋)/4}|Z|`. -/
theorem param_far_entry (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {m n : ℕ} {Yc : Set Torus} {s : Torus → ℂ}
    {κp : ℝ} (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined (S := S) m n Yc 𝔔 ω s Y Φ) {δI E : ℝ}
    (hδIδ : δI ≤ δ) (hE : 0 ≤ E) (c c' : LBond S)
    (hfar : ∀ ι, (meetCells (S := S) m n Yc (ω ι)).Nonempty → 2 * E ≤ (ω ι).dist (cm c) (cm c')) (Z : Mat) :
    ‖entry (∑' ι : ({ι | meetCells (S := S) m n Yc (ω ι) = ∅}ᶜ : Set I),
      walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ) c c' Z‖ ≤
      countND RW * B * (Real.exp (16 * κp) * Real.exp (-(δI / 2 * E)) *
        Real.exp (-(δI / 4 * S.dF (cm c) (cm c'))) * ‖Z‖) := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  set Jc : Set I := {ι | meetCells (S := S) m n Yc (ω ι) = ∅}ᶜ with hJc
  have hs := (param_parts hsep hδ hK hpw hdef).2.2.2.1
  have hentry : entry (∑' ι : Jc, walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ) c c' Z =
      ∑' ι : Jc, walkParam (S := S) m n Yc s (ω ι.1) • entry (K ι.1 Φ) c c' Z := by
    unfold entry
    rw [clm_tsum_apply hs, Pi.tsum_apply (clm_summable_apply hs (Pi.single c' Z))]
    rfl
  rw [hentry]
  have hadm : ∀ ι ∈ Jc, walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ := fun ι _ h =>
    hdef.1.mono (hdef.2 ι h)
  refine (partial_entry_coef hsep hB hK (fun ι => walkParam (S := S) m n Yc s (ω ι)) Jc Φ hadm c c' Z
    (by positivity) fun ι hι ha _ => ?_).2
  have hne : (meetCells (S := S) m n Yc (ω ι)).Nonempty := Set.nonempty_iff_ne_empty.2 hι
  have h2E := hfar ι hne
  have hd := dF_le_dist (ω ι) (cm c) (cm c')
  have hd0 := S.dF_nonneg (cm c) (cm c')
  have h1 := hpw ι (cm c) (cm c')
  have h2 := entry_le_of_family hRM hK ι Φ (hadm ι hι ha) c c' Z
  rw [zpow_zero, mul_one] at h2
  set dω := (ω ι).dist (cm c) (cm c')
  have hexp : Real.exp (δ / 2 * dω) * Real.exp (-(δ * dω)) ≤
      Real.exp (-(δI / 2 * E)) * Real.exp (-(δI / 4 * S.dF (cm c) (cm c'))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hdω0 : 0 ≤ dω := hd0.trans hd
    nlinarith
  have hb := hK.b_nonneg ι
  have hZ := norm_nonneg Z
  calc ‖walkParam (S := S) m n Yc s (ω ι)‖ * ‖entry (K ι Φ) c c' Z‖
      ≤ (Real.exp (16 * κp) * Real.exp (δ / 2 * dω)) * (b ι * Real.exp (-(δ * dω)) * ‖Z‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = b ι * Real.exp (16 * κp) * (Real.exp (δ / 2 * dω) * Real.exp (-(δ * dω))) * ‖Z‖ := by ring
    _ ≤ b ι * Real.exp (16 * κp) * (Real.exp (-(δI / 2 * E)) *
          Real.exp (-(δI / 4 * S.dF (cm c) (cm c')))) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hZ
    _ = b ι * (Real.exp (16 * κp) * Real.exp (-(δI / 2 * E)) *
          Real.exp (-(δI / 4 * S.dF (cm c) (cm c'))) * ‖Z‖) := by ring

omit [NeZero N] in
/-- **The distance of a walk which meets a cube of `σ₀`**: if `A ≤ d(y, z)` and `B ≤ d(z, y')` at the points `z` of
every cube `□̃'^{r+9}`, `r ≤ R_W`, which meets a cube of `σ₀`, then `d_ω(y, y') ≥ A + B` for every walk `ω` which meets
a cube of `σ₀`. -/
lemma far_of_dist {m n : ℕ} {Yc : Set Torus} (ω₀ : RWalk hD RW) (hne : (meetCells (S := S) m n Yc ω₀).Nonempty)
    (y y' : Fine) {A B : ℝ}
    (hDist : ∀ q' : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q' → ∀ r ≤ RW,
      (∃ x ∈ enl q' (r + 9), ∃ c0 ∈ paramCubes (S := S) m n Yc, S.ef x ∈ cell (piSide (S := S) m n) c0) →
      ∀ z ∈ enl q' (r + 9), A ≤ S.dF y z ∧ B ≤ S.dF z y') : A + B ≤ ω₀.dist y y' := by
  obtain ⟨c0, hc0, x, hx, hxc⟩ := hne
  obtain ⟨cb, hcb, hxcb⟩ := Set.mem_iUnion₂.1 hx
  exact dist_ge_of_cube ω₀ hcb y y' fun z hz =>
    hDist cb.1 (ω₀.mem cb hcb).1 cb.2 (ω₀.mem cb hcb).2 ⟨x, hxcb, c0, hc0, hxc⟩ z hz

/-- **The operator with parameters of the two families of `lem:unit-localised-positivity`(ii)** at a quadruple on
`Y(σ)` admissible for `𝔔_X`, with `s` vanishing on `σ₀ \ σ`: `Γ_S(s) = Γ_{J,K'} + 𝒟` with an operator `𝒟` whose entry
at `(c, c')` is at most `N_𝒟(C_U + C_Iγ)e^{16κ₁}e^{-δ_IE/2}e^{-δ_Id(c₋, c'₋)/4}` whenever the walks which meet a cube
of `σ₀` have `d_ω(c₋, c'₋) ≥ 2E`; `J`, `J'` are the indices whose walks meet no cube of `σ₀`. -/
theorem ulp_param_ops (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {𝔔 𝔔X : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hX : ∀ q r, 𝔔X q r ⊆ 𝔔 q r) {I : Type*} (ω : I → RWalk hD RW) (b : I → ℝ)
    (K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)) {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b K) {I' : Type*} (ω' : I' → RWalk hD RW)
    (b' : I' → ℝ) (K' : I' → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)) {CIγ δI : ℝ} (hCIγ : 0 ≤ CIγ)
    (hδI : 0 < δI) (hK' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔X CIγ 0 δI ω' b' K') (hδIU : δI ≤ δU)
    (h4L : 4 < S.L) {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (σ : Finset Torus) (s : Torus → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δI * (S.L : ℝ) ^ m) (hs : ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp)
    (hs0 : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔X (YSigma (S := S) m n Yc σ) Φ) :
    ∃ Dc : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
      (∀ f, opParam (S := S) m n Yc ω K s Φ f + opParam (S := S) m n Yc ω' K' s Φ f =
        ((∑' ι : {ι | meetCells (S := S) m n Yc (ω ι) = ∅}, K ι.1 Φ) +
          ∑' κ : {κ | meetCells (S := S) m n Yc (ω' κ) = ∅}, K' κ.1 Φ) f + Dc f) ∧
      ∀ (c c' : LBond S) {E : ℝ}, 0 ≤ E →
        (∀ ι, (meetCells (S := S) m n Yc (ω ι)).Nonempty → 2 * E ≤ (ω ι).dist (cm c) (cm c')) →
        (∀ κ, (meetCells (S := S) m n Yc (ω' κ)).Nonempty → 2 * E ≤ (ω' κ).dist (cm c) (cm c')) →
        ∀ Z, ‖entry Dc c c' Z‖ ≤ countND RW * (CU + CIγ) * Real.exp (16 * κp) * Real.exp (-(δI / 2 * E)) *
          Real.exp (-(δI / 4 * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hLm : (0 : ℝ) ≤ (S.L : ℝ) ^ m := by positivity
  have hδMU : 2 ^ 14 * κp ≤ δU * (S.L : ℝ) ^ m := hδM.trans (mul_le_mul_of_nonneg_right hδIU hLm)
  have hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δU / 2 * (ω ι).dist y y') :=
    fun ι y y' => parameter_walks_T hD h4L hMw hn hmn Yc s hκ hδU hδMU hs (ω ι) y y'
  have hpw' : ∀ κ y y', ‖walkParam (S := S) m n Yc s (ω' κ)‖ ≤
      Real.exp (16 * κp) * Real.exp (δI / 2 * (ω' κ).dist y y') :=
    fun κ y y' => parameter_walks_T hD h4L hMw hn hmn Yc s hκ hδI hδM hs (ω' κ) y y'
  have hdef : ParamDefined (S := S) m n Yc 𝔔 ω s (YSigma (S := S) m n Yc σ) Φ :=
    ⟨fun q r hq hr hsub => hX q r (hΦ q r hq hr hsub), fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h⟩
  have hdef' : ParamDefined (S := S) m n Yc 𝔔X ω' s (YSigma (S := S) m n Yc σ) Φ :=
    ⟨hΦ, fun κ h => X_sub_YSigma_of_ne hmn hpos hs0 (ω' κ) h⟩
  obtain ⟨-, hA, -, -, hsplit⟩ := param_parts hsep hδU hK hpw hdef
  obtain ⟨-, hA', -, -, hsplit'⟩ := param_parts hsep hδI hK' hpw' hdef'
  refine ⟨(∑' ι : ({ι | meetCells (S := S) m n Yc (ω ι) = ∅}ᶜ : Set I),
      walkParam (S := S) m n Yc s (ω ι.1) • K ι.1 Φ) +
    ∑' κ : ({κ | meetCells (S := S) m n Yc (ω' κ) = ∅}ᶜ : Set I'),
      walkParam (S := S) m n Yc s (ω' κ.1) • K' κ.1 Φ, fun f => ?_, fun c c' E hE hfar hfar' Z => ?_⟩
  · rw [hA, hA', hsplit, hsplit']
    simp only [add_apply]
    abel
  · have h1 := param_far_entry hsep hCU hδU hK hpw hdef hδIU hE c c' hfar Z
    have h2 := param_far_entry hsep hCIγ hδI hK' hpw' hdef' le_rfl hE c c' hfar' Z
    have hadd : ∀ A B : (LBond S → Mat) →L[ℂ] (LBond S → Mat), entry (A + B) c c' Z = entry A c c' Z + entry B c c' Z :=
      fun A B => rfl
    rw [hadd]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

end WalkFamilies
end CoreLean

end
