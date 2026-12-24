/-
The forward differences of the local vector operator `G_□` at the walk configuration (BALABAN_CORE.tex, the second
bound of `eq:vector-local-values`): `G_□(𝐔) = G_□((e^{i truncD B})^u)` (`GsD_frame`), its values vanish off the bonds of
the Dirichlet domain (`GsD_out`), so that the difference `D_{𝐔,ν}` of `G_□J` at a site is that at the gauge transform:
on the bonds near the domain the two configurations agree, and elsewhere both differences vanish
(`Dfw_frame_eq`); the bound is the second of `Gs_bounds_sfG`.

* `GsD_out`, `Dfw_frame_eq`; `cube_vec_grad_U`.
-/
module

public import CoreLean.WalkVecLocal

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`G_D` vanishes off the Dirichlet domain.** -/
lemma GsD_out [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (aa : ℝ) (ΩD : Set (Site (SequenceAverages.N0 T))) (ha : ((SequenceAverages.a0 T : ℝ) : ℂ) ≠ 0)
    (A : Form1 N (SequenceAverages.N0 T)) (μ : Fin 4) {x : Site (SequenceAverages.N0 T)} (hx : x ∉ ΩD) :
    GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha A μ x = 0 := by
  show (bondsOf ΩD μ).indicator (fun x => piProj hG ((Ring.inverse (ckern (piF1 hG ΩD)
    (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U aa ΩD ha)) A) μ x)) x = 0
  exact Set.indicator_of_notMem (fun h : x ∈ bondsOf ΩD μ => hx h.1) _

/-- **The forward difference of a function vanishing off `Ω_D`** is the same at two configurations which agree on the
bonds which begin within the distance `1` of `Ω_D`. -/
lemma Dfw_frame_eq (T : SeqDom) {ΩD : Set (Site (SequenceAverages.N0 T))} {U V : Config N (SequenceAverages.N0 T)}
    (hUU : ∀ μ x, x ∈ nearD T ΩD → U μ x = V μ x) (a : ℂ) (ν : Fin 4) {w : Site (SequenceAverages.N0 T) → Mat}
    (hw : ∀ x, x ∉ ΩD → w x = 0) (z : Site (SequenceAverages.N0 T)) : Dfw a U ν w z = Dfw a V ν w z := by
  by_cases hz : z ∈ nearD T ΩD
  · simp only [Dfw, hUU ν z hz]
  · have h0 : z ∉ ΩD := fun h => hz (mem_nearD_of_mem h)
    have h1 : z + unit _ ν ∉ ΩD := fun h =>
      hz ⟨_, h, by have := SFBounds.dinf_add_unit' T z ν; rwa [Blocks.dinf_comm] at this⟩
    simp only [Dfw, hw z h0, hw _ h1, sub_zero]
    simp [Ad]
/-- **The forward differences of the local vector `G_□` at the walk configuration**, for `J` supported in a block, with
the numbers of `Gs_bounds_sfG`. -/
theorem cube_vec_grad_U [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        r ≤ 4 → 2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) (r + 5)) U α α₁ →
          (∀ {y y' z : Site (SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom)},
            y ∈ detB (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq →
            y' ∈ detB (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq →
            z ∈ Blk (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq
              (((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y) y →
            ∀ {J : Fin 4 → Site (SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) → Mat} {F : ℝ},
              0 ≤ F →
              (∀ k x, ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^
                ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y' ≤ (Blocks.dinf x y' : ℝ) → J k x = 0) →
              (∀ x, nsq (fun k => J k x) ≤ F ^ 2) → ∀ ν : Fin 4,
              √(nsq fun k => Dfw (((SequenceAverages.a0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom : ℝ) : ℂ)) U ν
                  (GsD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hG (fun _ => True)
                  (fun W => LogM (W : Mat)) U 1 (cubeDir (S := S) hM hR hme heM (r := r) hq)
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne')
                  J k) z) ≤
                SequenceAverages.a0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom *
                  (Cg (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N)
                    (CsV (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N
                      (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (18 * (S.L : ℝ) ^ 2 * (α + α₁))
                      (cDec (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N
                        (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (18 * (S.L : ℝ) ^ 2 * (α + α₁))
                        (etaW (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁)))
                        Cₜ Koₜ (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N)))
                    (864 * Real.sqrt 8 * N * ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^ 8)
                    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) *
                    Real.exp (-(7 / 8 * (dsf1 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N) *
                      (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.dF y y')) *
                    (((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.L : ℝ) ^
                        ((cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq).sc y * F + 0))) := by
  obtain ⟨m0, hm0, a, KoW0, CW0, ha, hF⟩ := fine_ops_sfG G hGc hG hN hconn L hL
  obtain ⟨m1, hm1, a1, ha1, KoW, CW', Koₜ, Cₜ, hGs⟩ := Gs_bounds_sfG G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a a1, KoW, CW', Koₜ, Cₜ, lt_min ha ha1, ?_⟩
  intro S hM hR e m' r hme heM q hq hr he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS
  obtain ⟨B, u, huG, hBc, hUe, hval, hdiff⟩ := small_field_B G hG hα hα₁ hsum hS
  have hW := cubeDir_wide hM hR hme heM (r := r) hq he
  have hreg := regB hM hR hme heM (r := r) hq (by linarith) hval hdiff
  have hU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX B).gauge u μ x := fun μ x hx =>
    hUe μ x (near_mem_tcube hM hR hme heM hq hx
      (le_of_eq_of_le (dinf_self'' S x) (by norm_num)))
      (near_mem_tcube hM hR hme heM hq hx ((dinf_add_unit x μ).trans (by norm_num)))
  obtain ⟨hMC, -, -, -, -, -⟩ := hF (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL (le_trans (le_max_left _ _) hm)
    hRe B (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW hreg (by positivity)
    (hsa.trans (min_le_left _ _)) hBc u huG U hU
  have hUU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
        (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u μ x := fun μ x hx => by
    rw [hU μ x hx]; unfold Config.gauge cfgX truncD; split_ifs
    rfl
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hfr := GsD_frame hG (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hMC.hRM2' hMC.hn hW hUU 1
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne')
  obtain ⟨-, hgrad'⟩ := hGs (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL (le_trans (le_max_right _ _) hm) hRe B
    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW.hwide hreg (by positivity)
    (hsa.trans (min_le_right _ _)) hBc u huG
  intro y y' z hy hy' hz J F hF hJs hJb ν
  have key := hgrad' hy hy' hz (J := AdF1 (fun x => (u x)⁻¹) J) hF
    (fun k x hx => by show Ad (u x)⁻¹ (J k x) = 0; rw [hJs k x hx]; simp [Ad])
    (fun x => (nsq_AdF1_inv u hu J x).le.trans (hJb x)) ν
  have e : AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) u
      (AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (fun x => (u x)⁻¹) J) +
      DsUc ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
        (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) 0 = J := by
    funext μ x
    have e1 : AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) u
        (AdF1 (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (fun x => (u x)⁻¹) J) μ x =
        J μ x := by
      show Ad (u x) (Ad (u x)⁻¹ (J μ x)) = J μ x
      have := Ad_inv_Ad (u x)⁻¹ (J μ x)
      rwa [inv_inv] at this
    rw [Pi.add_apply, Pi.add_apply, e1]
    simp [DsUc, Dbw, Ad]
  rw [e] at key
  rw [hfr]
  have hw : ∀ k x, x ∉ cubeDir (S := S) hM hR hme heM (r := r) hq →
      GsD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hG (fun _ => True) (fun W => LogM (W : Mat))
        ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
          (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) 1 (cubeDir (S := S) hM hR hme heM (r := r) hq)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne') J k x = 0 :=
    fun k x hx => GsD_out hG _ _ _ _ _ J k hx
  have hpt : ∀ k, Dfw (((SequenceAverages.a0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom : ℝ) : ℂ)) U ν
      (GsD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hG (fun _ => True) (fun W => LogM (W : Mat))
        ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
          (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) 1 (cubeDir (S := S) hM hR hme heM (r := r) hq)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne') J k) z =
      Dfw (((SequenceAverages.a0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom : ℝ) : ℂ))
        ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
          (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) ν
      (GsD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hG (fun _ => True) (fun W => LogM (W : Mat))
        ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
          (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) 1 (cubeDir (S := S) hM hR hme heM (r := r) hq)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeLoc hM hR hme heM (r := r) hq).toSeqDom).ne') J k) z :=
    fun k => Dfw_frame_eq (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hUU _ ν (hw k) z
  simp only [hpt]
  exact key

end WalkLocal
end CoreLean

end
