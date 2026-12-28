module

public import CoreLean.WalkWideDomain
public import CoreLean.SFFineLocal
public import CoreLean.SFAssembly
public import CoreLean.LocalUnitsLoc
public import CoreLean.WalkW4

@[expose] public section

/-! # The terms of the scalar walks read the configuration near the Dirichlet domain

BALABAN_CORE.tex, `def:walk-cubes`(ii) and the proof of `thm:walks`. The term of a walk is a product of the local
inverses `G'_□`, which lie between the projections onto `Ω_D^□ ⊂ Ω_D`, of the cutoffs `h_□`, which commute with the
projection `Π` onto `Ω_D`, and of the commutators `K'(h_□)`. So only the compression `ΠΔ'_𝖺Π` enters, and two
configurations which agree on the bonds of the sites near `Ω_D` give the same terms (`walkTerm_near`) and the same
inverse `(Δ'_𝖺)^{-1}` on `Ω_D`.

* `walkTerm_congr_compress`: the statement in a ring;
* `cubeT_RL`, `cubeT_RM`, `cubeT_mM`, `cubeT_nT`: the sizes of the local sequence of a cube. -/

namespace CoreLean

namespace WalksG

variable {R : Type*} [Ring R] {D : Type*}

/-- The term of a walk reads `Δ` through its compression `PΔP` only, if the local inverses are compressed by `P` and
the cutoffs commute with `P`. -/
theorem walkTerm_congr_compress {P Δ Δ' : R} {h G : D → R} (hh : ∀ q, P * h q = h q * P) (hPG : ∀ q, P * G q = G q)
    (hGP : ∀ q, G q * P = G q) (hΔ : P * Δ * P = P * Δ' * P) (q₀ : D) (l : List D) :
    walkTerm Δ h G q₀ l = walkTerm Δ' h G q₀ l := by
  have hK : ∀ q, P * Kp Δ (h q) * P = P * Kp Δ' (h q) * P := fun q => by
    have e : ∀ X : R, P * Kp X (h q) * P = h q * (P * X * P) - P * X * P * h q := fun X => by
      calc P * Kp X (h q) * P = (P * h q) * X * P - P * X * (h q * P) := by unfold Kp; noncomm_ring
        _ = (h q * P) * X * P - P * X * (P * h q) := by rw [hh]
        _ = _ := by noncomm_ring
    rw [e, e, hΔ]
  have key : ∀ l : List D, P * (l.map fun q => Kp Δ (h q) * G q * h q).prod =
      P * (l.map fun q => Kp Δ' (h q) * G q * h q).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih =>
      have e : ∀ X Y : R, P * (Kp X (h q) * G q * h q * Y) = P * Kp X (h q) * P * G q * h q * (P * Y) := fun X Y => by
        calc P * (Kp X (h q) * G q * h q * Y) = P * Kp X (h q) * (P * (G q * P)) * h q * Y := by
              rw [hGP, hPG]; noncomm_ring
          _ = P * Kp X (h q) * P * G q * (P * h q) * Y := by noncomm_ring
          _ = _ := by rw [hh]; noncomm_ring
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, e, e, ih, hK]
  have e0 : ∀ Y : R, h q₀ * G q₀ * h q₀ * Y = h q₀ * G q₀ * h q₀ * (P * Y) := fun Y => by
    calc h q₀ * G q₀ * h q₀ * Y = h q₀ * (G q₀ * P) * h q₀ * Y := by rw [hGP]
      _ = h q₀ * G q₀ * (P * h q₀) * Y := by noncomm_ring
      _ = _ := by rw [hh]; noncomm_ring
  unfold walkTerm
  rw [e0, key, ← e0]

end WalksG

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldDecay SFBounds
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

include hme heM in
/-- `R_T L^{m_T} = L^e` for the local sequence of a cube. -/
lemma cubeT_RL {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
      (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
  change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
  rw [← pow_add]
  congr 1
  omega

include hme heM in
/-- **`2L ≤ R_T L^{m_T}`** for the local sequence of a cube, `e ≥ 2`. -/
lemma cubeT_RM {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) :
    2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
  rw [cubeT_RL hme heM hD hq]
  have hL : 3 ≤ S.L := S.three_le_L
  have h2 : S.L ^ 2 ≤ S.L ^ e := Nat.pow_le_pow_right (by omega) he
  have h3 : 2 * S.L ≤ S.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have : 2 * S.L ≤ S.L ^ e := h3.trans h2
  change 2 * (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ)
  exact_mod_cast this

include hme heM in
/-- `m_T = m'` for the local sequence of a cube, so `2 ≤ m_T` when `2 ≤ m'`. -/
lemma cubeT_mM {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hm2 : 2 ≤ m') :
    2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM :=
  hm2

include hme heM in
/-- The size condition of the torus of the local sequence of a cube, `2 ≤ m'`. -/
lemma cubeT_nT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hm2 : 2 ≤ m') :
    ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l :=
  hn_of_mM _ (cubeT_mM hme heM hD hq hm2)

variable [NeZero N]

/-- **The local inverses `G'_□` agree** at two configurations which agree on the bonds of the sites near `Ω_D`. -/
theorem localInverse_near [hW : Fact (WideDom S (S.ef ⁻¹' ΩD))] (he : 2 ≤ e) (hm2 : 2 ≤ m')
    {U V : Config N (SequenceAverages.N0 S)} (hUV : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x)
    (q : Cube S hM hR) :
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) =
      cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q) := by
  classical
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · have hsub : ∀ x, x ∈ scalarCubeDir (S := S) hM hR hme heM hD q → x ∈ S.ef ⁻¹' ΩD := fun x hx => by
      have h : scalarCubeDir (S := S) hM hR hme heM hD q =
        S.ef ⁻¹' ΩD ∩ cubeDir hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) := dite_eq_left hq
      exact (h ▸ hx).1
    have hNear : ∀ i (x : Site (SequenceAverages.N0 S)), x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
        U i x = V i x := fun i x ⟨y, hy, hxy⟩ => hUV i x ⟨y, hsub y hy, hxy⟩
    have hWideD : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) := by
      rw [scalarCubeDir_eq hM hR hme heM hD hq]
      exact cube_small_field_clipped_wide hM hR hme heM (inD_of_inDdir S hM hR hD hq) he (by norm_num) hW.out
    have hQ := Qpseq_local' (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2)
      (fun x hx => (hWideD.hwide x hx).1) hWideD (fun i x hx _ => hNear i x (mem_nearD_of_mem hx))
    have hG := Gp'_local (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U := U) (U' := V) hNear hQ
    have hop : ∀ W : Config N (SequenceAverages.N0 S), scalarCubeOp hM hR hme heM hD W q =
        DeltaS (cubeDS hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)) W
          (cubeW hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) W) := fun W => dite_eq_left hq
    rw [hop, hop]
    exact hG
  · have hop : ∀ W : Config N (SequenceAverages.N0 S), scalarCubeOp hM hR hme heM hD W q = 1 :=
      fun W => dite_eq_right hq
    rw [hop, hop]

/-- **The terms of the walks and `(Δ'_𝖺)^{-1}` on `Ω_D` agree** at two configurations which agree on the bonds of the
sites near `Ω_D`. -/
theorem walkTerm_near [hW : Fact (WideDom S (S.ef ⁻¹' ΩD))] (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {U V : Config N (SequenceAverages.N0 S)} (hUV : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) :
    (∀ (q : Cube S hM hR) (l : List (Cube S hM hR)),
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)) q l =
        WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q)) q l) ∧
    cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U)) =
      cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) := by
  classical
  have hQ := Qpseq_local' hRM hn (fun x hx => (hW.out.hwide x hx).1) hW.out
    (fun i x hx _ => hUV i x (mem_nearD_of_mem hx))
  refine ⟨fun q l => ?_, Gp'_local hUV hQ⟩
  rw [show (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)) =
    fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q) from
      funext fun q => localInverse_near hme heM hD he hm2 hUV q]
  have hsub : ∀ r, ∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
      piD (S.ef ⁻¹' ΩD) (piD (scalarCubeDir (S := S) hM hR hme heM hD r) f) =
          piD (scalarCubeDir (S := S) hM hR hme heM hD r) f ∧
        piD (scalarCubeDir (S := S) hM hR hme heM hD r) (piD (S.ef ⁻¹' ΩD) f) =
          piD (scalarCubeDir (S := S) hM hR hme heM hD r) f := fun r f => by
    have h : ∀ x, x ∈ scalarCubeDir (S := S) hM hR hme heM hD r → x ∈ S.ef ⁻¹' ΩD := fun x hx => by
      by_cases hr : (toDomainsDirichlet S hM hR hD).InD r
      · have h : scalarCubeDir (S := S) hM hR hme heM hD r =
          S.ef ⁻¹' ΩD ∩ cubeDir hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hr) := dite_eq_left hr
        exact (h ▸ hx).1
      · have h : scalarCubeDir (S := S) hM hR hme heM hD r = ∅ := dite_eq_right hr
        exact absurd (h ▸ hx) (Set.notMem_empty x)
    constructor <;> funext x <;> simp only [piD_apply] <;>
      by_cases hx : x ∈ scalarCubeDir (S := S) hM hR hme heM hD r
    · simp [hx, h x hx]
    · simp [hx]
    · simp [hx, h x hx]
    · simp [hx]
  refine WalksG.walkTerm_congr_compress (P := piD (S.ef ⁻¹' ΩD)) (fun r => ?_) (fun r => ?_) (fun r => ?_) ?_ q l
  · refine LinearMap.ext fun f => funext fun x => ?_
    change piD (S.ef ⁻¹' ΩD) (hCDir (N := N) S hM hR hD r f) x =
      ((hWDir S hM hR hD r x : ℝ) : ℂ) • piD (S.ef ⁻¹' ΩD) f x
    rw [piD_apply, piD_apply]
    split_ifs
    · rfl
    · rw [smul_zero]
  · refine LinearMap.ext fun f => ?_
    change piD (S.ef ⁻¹' ΩD) (cinv _ _ f) = cinv _ _ f
    rw [← P_cinv (piD_idem _) f, (hsub r _).1]
  · refine LinearMap.ext fun f => ?_
    change cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD V r)
      (piD (S.ef ⁻¹' ΩD) f) = cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD V r) f
    rw [← cinv_P (piD_idem _) (piD (S.ef ⁻¹' ΩD) f), (hsub r f).2, cinv_P (piD_idem _)]
  · rw [DeltaS_local_piD hUV hQ]

end WalkFamilies

end CoreLean
