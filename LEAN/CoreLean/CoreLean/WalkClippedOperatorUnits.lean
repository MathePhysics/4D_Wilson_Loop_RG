module

public import CoreLean.WalkScalarDirichletFrame
public import CoreLean.SFGaugeOps

@[expose] public section

/-! Invertibility of the block and vector operators on clipped walk cubes. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SFBounds SFBox CompressedInverse
  SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
/-- The clipped local block and vector kernels are invertible under the
cube smallness hypotheses and agreement near the retained domain. -/
theorem clipped_cube_block_vector_units (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let Q := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U
              let Qs := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U
              let GpD := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
              IsUnit (ckern (piB T hG D) (Mop GpD Q Qs)) ∧
                IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True)
                  (fun W => LogM (W : Mat)) U 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'))) := by
  obtain ⟨m₀, hm₀, a, ha, hExist⟩ := ops_exist_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let log (W : Matˣ) := LogM (W : Mat)
  obtain ⟨hW, B, u, hu, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let U' := (cfgX (truncD T D B)).gauge u
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      U μ x = U' μ x := by
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => u x * expU (Complex.I • X) *
      (u (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    have hm : 1 ≤ T.L ^ T.mM := Nat.one_le_pow _ _ T.Lpos
    have : 2 * T.L ≤ T.R * T.L ^ T.mM :=
      h2.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < T.L ^ T.mM))
    exact_mod_cast this
  have hT2 : 2 ≤ T.mM := hm₀.trans hm
  have hn := hn_of_mM T hT2
  have hUD (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ D)
      (_ : x + unit _ μ ∈ D) : U μ x = U' μ x := hUU μ x (mem_nearD_of_mem hx)
  have hDom (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D :=
    (hW.hwide x hx).1
  have hQp := Qpseq_local' hRM hn hDom hW hUD
  have hQ := Qseq_local' hRM hn hDom hW hUD
  have hQps := QpseqStar_local hQp
  obtain ⟨_, hKB, hKF⟩ := hExist T hTl hm hTr B α D hW.hwide hreg
    (by dsimp [α]; positivity) ha' hBc u hu
  let ha₀ := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne'
  change IsUnit (ckern (piB T hG D) (Mop
      (Gp T hG (fun _ => True) log U 1 D) (Qpseq T (fun _ => True) log U)
      (QpseqStar T (fun _ => True) log U))) ∧
    IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) log U 1 D ha₀))
  constructor
  · dsimp only [log]
    rw [Gp_local hG hUU hQp 1, hQp, hQps]
    exact hKB
  · let P : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := piF1 hG D
    let F (A : Config N (SequenceAverages.N0 T)) := DeltaAD T hG (fun _ => True) log A 1 D ha₀
    have hF : P * F U * P = P * F U' * P := DeltaAD_local hG hUU hQp hQ 1 ha₀
    have hcorner : ckern P (F U) = ckern P (F U') :=
      congrArg (fun A => A + (1 - P)) hF
    change IsUnit (ckern P (F U))
    exact hcorner.symm ▸ hKF

end WalkLocal
end CoreLean
