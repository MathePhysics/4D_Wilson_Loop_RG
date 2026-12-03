import CoreLean.WalkScalarDirichletLocality
import CoreLean.SFFineOps

/-! Gauge covariance of the concrete retained scalar walks. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 4600000 in
-- The retained commutator is evaluated in the local sequence at its supported sites.
/-- The retained scalar factors intertwine the change from a local
reference configuration to a gauge frame. -/
theorem scalar_dirichlet_factor_intertwines_frame
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U V : Config N (SequenceAverages.N0 S)) (u : Fine → Matˣ) (hM₃ : 3 ≤ S.mM)
    (hGp : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      Gp' T.toDomSeq U (Wf T U) D =
        SFCov.AdL0 T u * Gp' T.toDomSeq V (Wf T V) D * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hDl : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      piD (N := N) (n := SequenceAverages.N0 T) D * DeltaS T.toDomSeq U (Wf T U) =
        piD (N := N) (n := SequenceAverages.N0 T) D *
          DeltaS T.toDomSeq (V.gauge u) (Wf T (V.gauge u)))
    (hDg : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      DeltaS T.toDomSeq (V.gauge u) (Wf T (V.gauge u)) * SFCov.AdL0 T u =
        SFCov.AdL0 T u * DeltaS T.toDomSeq V (Wf T V)) :
    let P : Op := piD (S.ef ⁻¹' ΩD)
    let A := SFCov.AdL0 S u
    let H := hCDir (N := N) S hM hR hD q
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let K := fun U => cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
    let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
    K U * A = A * K V ∧ E U * A = A * E V := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let A := SFCov.AdL0 S u
  let B := SFCov.AdL0 S (fun x => (u x)⁻¹)
  let H := hCDir (N := N) S hM hR hD q
  let h := hWDir S hM hR hD q
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let K := fun (U : Config N (SequenceAverages.N0 S)) =>
    cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let spec := cubeLoc hM hR hme heM (r := 0) hqt
  have hK0 : K U = A * K V * B := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    exact hGp
  have hK : K U * A = A * K V := by
    rw [hK0, mul_assoc, show B * A = 1 from SFCov.AdL0_inv_mul S u, mul_one]
  refine ⟨hK, ?_⟩
  apply LinearMap.ext
  intro f
  funext x
  let v := K V (H f)
  have hAH : H (A f) = A (H f) := hmul_AdL0 (S := S) u h f
  have hKf : K U (H (A f)) = A v := by
    rw [hAH]
    exact LinearMap.congr_fun hK (H f)
  change (piD (S.ef ⁻¹' ΩD) (fun z => commE S.toDomSeq U (Wf S U) h z (K U (H (A f))))) x =
    Ad (u x) ((piD (S.ef ⁻¹' ΩD) (fun z => commE S.toDomSeq V (Wf S V) h z v)) x)
  rw [hKf, piD_apply, piD_apply]
  split_ifs with hxR
  · by_cases hxQ : bc S.toDomSeq x ∈ ptsQ hM hR (q := q)
    · have hxD : x ∈ D := by
        simp only [D, scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
        exact ⟨hxR, ptsQ_mem_cubeD hM hR hqt hme heM hM₃ hxQ rfl⟩
      have hsc : spec.toSeqDom.toDomSeq.sc x = S.toDomSeq.sc x :=
        sc_local_eq spec fun n => agree hR hme heM (by norm_num)
          (isWalkCube_of_InD hM hR hqt) x
          ((near_of_ptsQ hM hR hqt hM₃ hxQ rfl).trans
            (by push_cast; linarith [sM_pos (S := S) q.1])) n
      have h₁ := commE_local spec U h hsc (A v)
      have h₂ := commE_piD T.toDomSeq T.toDomSeq U (V.gauge u)
        (Wf T U) (Wf T (V.gauge u)) D hDl h hxD (A v)
      have h₃ := commE_gauge (S := T) V (V.gauge u) (Wf T V) (Wf T (V.gauge u)) u hDg h x v
      exact h₁.trans (h₂.trans (h₃.trans (congrArg (Ad (u x)) (commE_local spec V h hsc v).symm)))
    · have h₁ := dirichlet_scalar_commutator_vanish hM hR hD U q (A v) x hxQ
      have h₂ := dirichlet_scalar_commutator_vanish hM hR hD V q v x hxQ
      rw [h₁, h₂]
      simp [Ad]
  · simp [Ad]

omit [NeZero N] in
private lemma AdL0_mul_field (u v : Fine → Matˣ) :
    SFCov.AdL0 S (fun x => u x * v x) = SFCov.AdL0 S u * SFCov.AdL0 S v := by
  apply LinearMap.ext
  intro f
  funext x
  change Ad (u x * v x) (f x) = Ad (u x) (Ad (v x) (f x))
  exact Ad_mul _ _ _

private lemma intertwine_cancel_frame {R : Type*} [Monoid R]
    (A A₀ B₀ X Y Z : R) (hInv : A₀ * B₀ = 1)
    (hX : X * A₀ = A₀ * Z) (hY : Y * (A * A₀) = (A * A₀) * Z) :
    Y * A = A * X := by
  calc
    _ = (Y * (A * A₀)) * B₀ := by simp only [mul_assoc, hInv, mul_one]
    _ = (A * (A₀ * Z)) * B₀ := by rw [hY, mul_assoc A A₀ Z]
    _ = (A * (X * A₀)) * B₀ := by rw [hX]
    _ = _ := by simp only [mul_assoc, hInv, mul_one]

set_option maxHeartbeats 5600000 in
-- Both configurations use the same small field, with gauge transformations composed at each site.
/-- The scalar factors intertwine a gauge transformation under local
smallness on the fifth enlarged cube. -/
theorem scalar_dirichlet_factors_covariant (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ),
          (∀ x, u x ∈ G.carrier) →
        ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        ∀ q : (WalkBridge.toScales S hM hR).Idx,
          ((toDomainsDirichlet S hM hR hD).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) U α₀ α₁) →
          let A := SFCov.AdL0 S u
          let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := piD (S.ef ⁻¹' ΩD)
          let H := hCDir (N := N) S hM hR hD q
          let K := fun U => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD U q)
          let E := fun U => P * (WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H * K U * H)
          K (U.gauge u) * A = A * K U ∧ E (U.gauge u) * A = A * E U := by
  classical
  obtain ⟨m₀, hm₀, a, _, _, ha, hOps⟩ := fine_ops_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hR₀ ΩD hD hW U u hu α₀ α₁ hα₀ hα₁ hα hsmall q hqsmall
  dsimp only
  let D : Set (Site (SequenceAverages.N0 S)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let O := Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)
  let A := SFCov.AdL0 S u
  let P : O := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD q
  let K := fun V : Config N (SequenceAverages.N0 S) =>
    cinv (piD D) (scalarCubeOp hM hR hme heM hD V q)
  let E := fun V => P * (WalksG.Kp (DeltaS S.toDomSeq V (Wf S V)) H * K V * H)
  change K (U.gauge u) * A = A * K U ∧ E (U.gauge u) * A = A * E U
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hD₀ : D = ∅ := by simp [D, scalarCubeDir, hq]
    have hP₀ : (piD D : O) = 0 := by
      apply LinearMap.ext
      intro f
      funext x
      simp [piD_apply, hD₀]
    simp [K, E, hH, cinv, hP₀]
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  obtain ⟨hWide, X, v, hv, hX, hReg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hW he hq U U (fun _ _ _ => rfl)
      hα₀ hα₁ hα (hqsmall hq)
  have hL_T : T.L = L := hSL
  have hM_T : m₀ ≤ T.mM := hm
  have hR_T : 21 * L ≤ T.R := hR₀
  have hαp : 0 ≤ α := by dsimp only [α]; positivity
  let V := cfgX (truncD T D X)
  let A₀ := SFCov.AdL0 S v
  let B₀ := SFCov.AdL0 S (fun x => (v x)⁻¹)
  let w : Site (SequenceAverages.N0 S) → Matˣ := fun x => u x * v x
  have hwG : ∀ x, w x ∈ G.carrier := fun x => G.carrier.mul_mem (hu x) (hv x)
  have hUw (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ nearD T D) :
      U.gauge u μ x = (cfgX X).gauge w μ x := by
    change u x * U μ x * (u (x + unit _ μ))⁻¹ =
      (u x * v x) * cfgX X μ x * (u (x + unit _ μ) * v (x + unit _ μ))⁻¹
    rw [hU μ x hx]
    simp only [Config.gauge, _root_.mul_inv_rev, mul_assoc]
  obtain ⟨_, _, hGp, _, hDl, hDg⟩ :=
    hOps T hL_T hM_T hR_T X α D hWide hReg hαp hsmall hX v hv U hU
  obtain ⟨_, _, hGp', _, hDl', hDg'⟩ :=
    hOps T hL_T hM_T hR_T X α D hWide hReg hαp hsmall hX w hwG (U.gauge u) hUw
  have hvInter : K U * A₀ = A₀ * K V ∧ E U * A₀ = A₀ * E V :=
    scalar_dirichlet_factor_intertwines_frame hM hR hme heM hD hq U V v hM₃ hGp hDl hDg
  have hwInter : K (U.gauge u) * SFCov.AdL0 S w = SFCov.AdL0 S w * K V ∧
      E (U.gauge u) * SFCov.AdL0 S w = SFCov.AdL0 S w * E V :=
    scalar_dirichlet_factor_intertwines_frame hM hR hme heM hD hq (U.gauge u) V w
      hM₃ hGp' hDl' hDg'
  rw [show SFCov.AdL0 S w = A * A₀ from AdL0_mul_field u v] at hwInter
  have hInv : A₀ * B₀ = 1 := SFCov.AdL0_mul_inv S v
  exact ⟨intertwine_cancel_frame _ _ _ _ _ _ hInv hvInter.1 hwInter.1,
    intertwine_cancel_frame _ _ _ _ _ _ hInv hvInter.2 hwInter.2⟩

private lemma applyE_intertwines {D V : Type*} (E F : D → V → V) (A : V → V) (l : List D) (v : V)
    (h : ∀ q ∈ l, ∀ w, F q (A w) = A (E q w)) :
    WalksG.applyE F l (A v) = A (WalksG.applyE E l v) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [WalksG.applyE]
      rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), h q List.mem_cons_self]

set_option maxHeartbeats 4100000 in
-- The common conjugation cancels at each intermediate factor.
/-- The retained scalar walk is gauge covariant. The field needs
local smallness on the active cubes used by the walk. -/
theorem scalar_dirichlet_walk_covariant (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ),
          (∀ x, u x ∈ G.carrier) →
        ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        ∀ (q : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx),
          (∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z →
            SmallOn G S z.1 (tcube S z.1 (cubeC (S := S) hM hR (q := z)) 5) U α₀ α₁) →
          let A := SFCov.AdL0 S u
          let B := SFCov.AdL0 S (fun x => (u x)⁻¹)
          let H := hCDir (N := N) S hM hR hD
          let K := fun U q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
            (scalarCubeOp hM hR hme heM hD U q)
          let Δ := fun U => DeltaS S.toDomSeq U (Wf S U)
          WalksG.walkTerm (Δ (U.gauge u)) H (K (U.gauge u)) q l =
            A * WalksG.walkTerm (Δ U) H (K U) q l * B := by
  classical
  obtain ⟨m₀, hm₀, a, ha, hF⟩ := scalar_dirichlet_factors_covariant G hGc hG hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hR₀ ΩD hD hwide U u hu α₀ α₁ hα₀ hα₁ hα hsmall q l hlocal
  dsimp only
  let W := U.gauge u
  let A := SFCov.AdL0 S u
  let B := SFCov.AdL0 S (fun x => (u x)⁻¹)
  let H := hCDir (N := N) S hM hR hD
  let K := fun (U : Config N (SequenceAverages.N0 S)) q =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun (U : Config N (SequenceAverages.N0 S)) => DeltaS S.toDomSeq U (Wf S U)
  let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := piD (S.ef ⁻¹' ΩD)
  let E := fun U q => P * (WalksG.Kp (Δ U) (H q) * K U q * H q)
  have hE (z : (WalkBridge.toScales S hM hR).Idx) (hz : z ∈ q :: l) :
      K W z * A = A * K U z ∧ E W z * A = A * E U z :=
    hF S hSL hM hR hme heM hM₃ he hm hR₀ hD hwide U u hu α₀ α₁ hα₀ hα₁ hα hsmall z (hlocal z hz)
  have hHA : H q * A = A * H q :=
    LinearMap.ext fun f => hmul_AdL0 (S := S) u (hWDir S hM hR hD q) f
  have hFirst : (H q * K W q * H q) * A = A * (H q * K U q * H q) := by
    calc
      _ = H q * K W q * (A * H q) := by rw [← hHA, mul_assoc]
      _ = (H q * (K W q * A)) * H q := by noncomm_ring
      _ = (H q * (A * K U q)) * H q := by rw [(hE q List.mem_cons_self).1]
      _ = (A * H q) * K U q * H q := by rw [← hHA, mul_assoc (H q) A]
      _ = _ := by simp only [mul_assoc]
  have hWalk : WalksG.walkTerm (Δ W) H (K W) q l * A =
      A * WalksG.walkTerm (Δ U) H (K U) q l := by
    apply LinearMap.ext
    intro f
    change WalksG.walkTerm (Δ W) H (K W) q l (A f) =
      A (WalksG.walkTerm (Δ U) H (K U) q l f)
    rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD W,
      scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
    let v := WalksG.applyE (fun z w => E U z w) l f
    have hTail : WalksG.applyE (fun z w => E W z w) l (A f) = A v :=
      applyE_intertwines (fun z w => E U z w) (fun z w => E W z w) A l f
        (fun z hz w => LinearMap.congr_fun (hE z (List.mem_cons_of_mem _ hz)).2 w)
    change (H q * K W q * H q) (WalksG.applyE (fun z w => E W z w) l (A f)) =
      A ((H q * K U q * H q) v)
    exact (congrArg (fun w => (H q * K W q * H q) w) hTail).trans (LinearMap.congr_fun hFirst v)
  change WalksG.walkTerm (Δ W) H (K W) q l = A * WalksG.walkTerm (Δ U) H (K U) q l * B
  calc
    _ = (WalksG.walkTerm (Δ W) H (K W) q l * A) * B := by
      rw [mul_assoc, show A * B = 1 from SFCov.AdL0_mul_inv S u, mul_one]
    _ = _ := by rw [hWalk]

/-- Gauge transformations that agree on the sites of the enlarged
walk cubes act identically on the walk. -/
theorem scalar_dirichlet_walk_gauge_extension_independent (U : Config N (SequenceAverages.N0 S))
    (u v : Fine → Matˣ) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) (hwide : WideDom S (S.ef ⁻¹' ΩD))
    (q : Cube) (l : List Cube)
    (h : ∀ z ∈ q :: l, ∀ x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → u x = v x) :
    let H := hCDir (N := N) S hM hR hD
    let K := fun U q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := fun U => DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm (Δ (U.gauge u)) H (K (U.gauge u)) q l =
      WalksG.walkTerm (Δ (U.gauge v)) H (K (U.gauge v)) q l := by
  apply scalar_dirichlet_walk_local_on_cubes hM hR hme heM hD _ _ hM₃ hm he hR₀ hwide q l
  intro z hz μ x hx hx'
  change u x * U μ x * (u (x + unit _ μ))⁻¹ = v x * U μ x * (v (x + unit _ μ))⁻¹
  rw [h z hz x hx, h z hz (x + unit _ μ) hx']

end CoreLean.WalkLocal
