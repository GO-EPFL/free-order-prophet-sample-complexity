import FreeOrder.Lower.Parameters

/-! The statistical lower bound, with all constants uniform over the
horizon and the learner. The only analytic input to this reduction is
the finite approximation for the perturbed law. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Lower.HillKertz

set_option maxHeartbeats 1000000 in
theorem hard_pair_of_second {c : ℝ} (hc : 0 < c) (h1 : c < 1)
    (hr : (∫ x in Ioo (0:ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)
    (hs : ∃ E : ℝ, 0 < E ∧ SecondEstimate hc h1 E) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ IdenticalPair c ε D := by
  obtain ⟨E₀,hE₀,hfirst⟩ := first_world_uniform hc h1 hr
  obtain ⟨E₁,hE₁,hsecond⟩ := hs
  let E := E₀+E₁
  let V := coordinate c 1
  let M := V+2+(V+2)
  let K := scaleConstant c
  let ρ := lowMass hc h1
  let d := floorSlope c/4
  have hV : 0 < V := endpoint_pos hc h1
  have hK : 0 < K := scaleConstant_pos hc h1
  have hρ : 0 < ρ := lowMass_pos hc h1
  have hd : 0 < d := div_pos (floor_pos hc h1) (by norm_num)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨l,u,hl,hlu,hu,hv⟩ := continuation_window hV (continuation_zero hc h1)
    (continuation_end hc h1 hr) (continuation_continuous hc h1).continuousOn
    (continuation_mono hc h1)
  let R := ((u-l)/2)*d*ρ*(V/8)^2/16
  let U := (V/16)*(ρ/2)
  have hw := sub_pos.mpr hlu
  have hR : 0 < R := by unfold R; positivity
  have hU : 0 < U := by unfold U; positivity
  obtain ⟨a,ha,haV,hpath,hgap⟩ := collar_choice hV hK hR
  obtain ⟨L,hL,hsplice⟩ := splice_exists hc h1 ha haV
  obtain ⟨α,hα,hαU,hinfo,ht⟩ := amplitude_choice hV hK ha hL hR hU hρ (infoCost_pos hc h1 ha L)
  let T := R*α^2
  let D := max (max (4+2*V) (4/(u-l))) (max (8*E/T) (64*E/(V*α)))
  let ε := T/(2*M)
  have hT : 0 < T := by unfold T; positivity
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨hD,h4,h2V,hwin,hdef,hscale⟩ :=
    scale_sizes (D:=D) (E:=E) hα hV hT hw rfl
  refine ⟨ε,D,hε,hD,?_⟩
  intro n k _hn hnk
  let x := (k:ℝ)+1
  let H := D*x
  let θ := α/Real.sqrt x
  have hx : 1 ≤ x := by unfold x; simp
  have hx0 := zero_lt_one.trans_le hx
  have hDH : D ≤ H := le_mul_of_one_le_right hD.le hx
  have hH := hD.trans_le hDH
  have hn : 0 < (n:ℝ) := hH.trans_le hnk
  haveI : NeZero n := ⟨(by exact_mod_cast hn : 0 < n).ne'⟩
  have hVH : V < H := lt_of_lt_of_le (by linarith : V < D) hDH
  obtain ⟨hθ,hθ',hθV,hKθ,hLθ⟩ := ht k
  have hθp : 0 < θ := hθ
  obtain ⟨B⟩ := hsplice (1+θ) (by constructor <;> unfold θ <;> linarith)
    (by rw [add_sub_cancel_left]; exact hLθ)
  rw [add_sub_cancel_left] at B
  let p := (1/(n:ℝ))/H
  let q := (1+θ)*p
  obtain ⟨hp,hq,hbase,hpH,hqH⟩ := atom_parameters (n:=n) (h4.trans hDH) hθp hθ'
  have hp' : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.trans (by norm_num)⟩
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.trans (by norm_num)⟩
  have hsum : 4 ≤ (u-l)*n := hwin.trans (mul_le_mul_of_nonneg_left (hDH.trans hnk) hw.le)
  have htest := splice_test (k:=k) B ha (by change 2*a ≤ V; linarith) (h4.trans hDH) hVH
    hp hq hbase rfl hα rfl hθ' hinfo hε hl hlu hu hv hsum
  obtain ⟨h₀,g₀⟩ := hfirst hp' hH hVH.le hpH
  obtain ⟨h₁,g₁⟩ := hsecond B ha haV hθp hθ' hθV hKθ hq' hH (h2V.trans hDH) hqH
  let e := 1/(n:ℝ)+1/H
  have hen : 0 ≤ e := by unfold e; positivity
  have hsmall : E * e ≤ V*θ/32 := scale_error hx hn hH hnk le_rfl hV hα hscale
  have hsm₀ : E₀*e ≤ V*θ/32 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE₁.le) hen).trans hsmall
  have hsm₁ : E₁*e ≤ V*θ/32 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE₀.le) hen).trans hsmall
  have hleft : E₀*e ≤ V*θ/16 := by linarith only [hsm₀,mul_pos hV hθp]
  have hright : 5*a*K*θ + E₁*e ≤ V*θ/16 := by
    linarith only [hsm₁,mul_le_mul_of_nonneg_right hpath hθp.le]
  have hg : 5*a*K^2*α^2 ≤ T/4 := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right hgap (sq_nonneg α)]
  have htotal : 5*a*K^2*θ^2 + E*e + ε/x*M ≤ T/x :=
    absorb_defects hT hM hx0 hn hH hg hdef hnk le_rfl
  have hmin : min ((V/16)*(ρ/2)) (((u-l)/2)*d*ρ*(V/8)^2*α^2/16) = T := by
    rw [show ((u-l)/2)*d*ρ*(V/8)^2*α^2/16 = R*α^2 by unfold R; ring]
    exact min_eq_right hαU
  have hres := htest (fun m hm => (h₀ m hm).trans hleft) (fun m hm => (h₁ m hm).trans hright)
  let P := (curve hc h1).world n hp' hH.le
  let Q := B.shifted.world n hq' hH.le
  let μ := replaceLaw ((curve hc h1).ordinary n) p H
  let ν := replaceLaw (B.shifted.ordinary n) q H
  have hcost : ((bellman μ)^[n] 0-c*P.expectedMaximum) +
      ((bellman ν)^[n] 0-c*Q.expectedMaximum) + ε/x*M ≤
        min ((V/16)*(ρ/2)) (((u-l)/2)*d*ρ*(V/8)^2*α^2/16) / x := by
    rw [hmin]
    have hce : E₀*e + (5*a*K^2*θ^2 + E₁*e) + ε/x*M ≤ T/x := by
      unfold E at htotal
      linarith only [htotal]
    exact le_trans (add_le_add (add_le_add g₀ g₁) le_rfl) hce
  obtain ⟨hP,hQ,hb₀,hb₁,hloss⟩ := hres hcost
  exact ⟨P,Q,hP,hQ,fun _ _ => rfl,fun _ _ => rfl,hb₀,hb₁,hloss⟩

end FreeOrder.Lower.HillKertz
end
