import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q845xRead1 : Source := (((Grid.page11776.discount.slice 128 1).append 1 (Grid.page12288.discount.pull 2 0x0)).append 3 (Grid.page12800.discount.slice 256 1))
private theorem q845xRead1Ok : q845xRead1.Valid 4 Sample.v :=
  (((Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x0)).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q845xRead2 : Source := (((Grid.page12288.discount.slice 0 1).append 1 (Grid.page12800.discount.pull 2 0x20100)).append 3 (Grid.page13824.discount.slice 0 1))
private theorem q845xRead2Ok : q845xRead2.Valid 4 Sample.v :=
  (((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.pullFull 2 0x20100)).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q845xRead3 : Source := (Grid.page0.discount.pull 4 0x381b8dc6d)
private theorem q845xRead3Ok : q845xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x381b8dc6d)
private def q845xRead4 : Source := (Grid.page0.discount.pull 4 0x389bcde6e)
private theorem q845xRead4Ok : q845xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x389bcde6e)
private def q845xRead5 : Source := (Grid.page5120.discount.pull 4 0x98c6e370c)
private theorem q845xRead5Ok : q845xRead5.Valid 4 Sample.v :=
  (Grid.verified5120.1.pullFull 4 0x98c6e370c)
private def q845xRead6 : Source := (Grid.page5120.discount.pull 4 0x99472390d)
private theorem q845xRead6Ok : q845xRead6.Valid 4 Sample.v :=
  (Grid.verified5120.1.pullFull 4 0x99472390d)
private def q845xRead7 : Source := ((Grid.page10752.discount.pull 3 0x36b5229).append 3 (Grid.page11264.discount.slice 267 1))
private theorem q845xRead7Ok : q845xRead7.Valid 4 Sample.v :=
  ((Grid.verified10752.1.pullFull 3 0x36b5229).append (Grid.verified11264.1.slice (i:=267) (m:=1) (by decide +kernel)))
private def q845xRead8 : Source := (((Grid.page11264.discount.slice 468 1).append 1 (Grid.page12288.discount.slice 47 1)).append 2 ((Grid.page11776.discount.slice 394 1).append 1 (Grid.page12288.discount.slice 485 1)))
private theorem q845xRead8Ok : q845xRead8.Valid 4 Sample.v :=
  (((Grid.verified11264.1.slice (i:=468) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=47) (m:=1) (by decide +kernel))).append ((Grid.verified11776.1.slice (i:=394) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=485) (m:=1) (by decide +kernel))))
private def q845xRead9 : Source := (((Grid.aux512.phi.pull 2 0x1a02b).append 2 (Grid.aux768.phi.slice 117 1)).append 3 (Grid.aux1024.phi.slice 26 1))
private theorem q845xRead9Ok : q845xRead9.Valid 4 Sample.phi :=
  (((Grid.certified512.phi.short 2 0x1a02b (by decide +kernel)).append (Grid.certified768.phi.slice (i:=117) (m:=1) (by decide +kernel))).append (Grid.certified1024.phi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead10 : Source := (((Grid.aux512.dphi.pull 2 0x1a02b).append 2 (Grid.aux768.dphi.slice 117 1)).append 3 (Grid.aux1024.dphi.slice 26 1))
private theorem q845xRead10Ok : q845xRead10.Valid 4 Sample.dphi :=
  (((Grid.certified512.dphi.short 2 0x1a02b (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=117) (m:=1) (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead11 : Source := (((Grid.aux512.dphi.pull 2 0x1a22c).append 2 (Grid.aux768.dphi.slice 118 1)).append 3 (Grid.aux1024.dphi.slice 27 1))
private theorem q845xRead11Ok : q845xRead11.Valid 4 Sample.dphi :=
  (((Grid.certified512.dphi.short 2 0x1a22c (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=118) (m:=1) (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=27) (m:=1) (by decide +kernel)))
private def q845xRead12 : Source := ((Grid.aux1024.phi.pull 2 0xac56).append 2 (Grid.aux1280.phi.pull 2 0x1e825))
private theorem q845xRead12Ok : q845xRead12.Valid 4 Sample.phi :=
  ((Grid.certified1024.phi.short 2 0xac56 (by decide +kernel)).append (Grid.certified1280.phi.short 2 0x1e825 (by decide +kernel)))
private def q845xRead13 : Source := ((Grid.aux1024.dphi.pull 2 0xac56).append 2 (Grid.aux1280.dphi.pull 2 0x1e825))
private theorem q845xRead13Ok : q845xRead13.Valid 4 Sample.dphi :=
  ((Grid.certified1024.dphi.short 2 0xac56 (by decide +kernel)).append (Grid.certified1280.dphi.short 2 0x1e825 (by decide +kernel)))
private def q845xRead14 : Source := ((Grid.aux1024.dphi.pull 2 0xae57).append 2 (Grid.aux1280.dphi.pull 2 0x1ea26))
private theorem q845xRead14Ok : q845xRead14.Valid 4 Sample.dphi :=
  ((Grid.certified1024.dphi.short 2 0xae57 (by decide +kernel)).append (Grid.certified1280.dphi.short 2 0x1ea26 (by decide +kernel)))
private def q845xRead15 : Source := (((Grid.aux512.sinc.pull 2 0x1a02b).append 2 (Grid.aux768.sinc.slice 117 1)).append 3 (Grid.aux1024.sinc.slice 26 1))
private theorem q845xRead15Ok : q845xRead15.Valid 4 Sample.sinc :=
  (((Grid.certified512.sinc.short 2 0x1a02b (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=117) (m:=1) (by decide +kernel))).append (Grid.certified1024.sinc.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead16 : Source := ((Grid.aux1024.sinc.pull 2 0xae57).append 2 (Grid.aux1280.sinc.pull 2 0x1ea26))
private theorem q845xRead16Ok : q845xRead16.Valid 4 Sample.sinc :=
  ((Grid.certified1024.sinc.short 2 0xae57 (by decide +kernel)).append (Grid.certified1280.sinc.short 2 0x1ea26 (by decide +kernel)))
private def q845xRead17 : Source := (((Grid.aux512.th.pull 2 0x1a02b).append 2 (Grid.aux768.th.slice 117 1)).append 3 (Grid.aux1024.th.slice 26 1))
private theorem q845xRead17Ok : q845xRead17.Valid 4 Sample.th :=
  (((Grid.certified512.th.short 2 0x1a02b (by decide +kernel)).append (Grid.certified768.th.slice (i:=117) (m:=1) (by decide +kernel))).append (Grid.certified1024.th.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead18 : Source := ((Grid.aux1024.th.pull 2 0xae57).append 2 (Grid.aux1280.th.pull 2 0x1ea26))
private theorem q845xRead18Ok : q845xRead18.Valid 4 Sample.th :=
  ((Grid.certified1024.th.short 2 0xae57 (by decide +kernel)).append (Grid.certified1280.th.short 2 0x1ea26 (by decide +kernel)))
private def q845xRead19 : Source := (((Grid.page11776.discount.slice 320 1).append 1 (Grid.page12288.discount.pull 2 0x30180)).append 3 (Grid.page13312.discount.slice 128 1))
private theorem q845xRead19Ok : q845xRead19.Valid 4 Sample.v :=
  (((Grid.verified11776.1.slice (i:=320) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x30180)).append (Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q845xRead20 : Source := ((Grid.aux768.phi.pull 2 0x1102b).append 2 (Grid.aux1024.phi.pull 2 0x1f842))
private theorem q845xRead20Ok : q845xRead20.Valid 4 Sample.phi :=
  ((Grid.certified768.phi.short 2 0x1102b (by decide +kernel)).append (Grid.certified1024.phi.short 2 0x1f842 (by decide +kernel)))
private def q845xRead21 : Source := ((Grid.aux768.dphi.pull 2 0x1102b).append 2 (Grid.aux1024.dphi.pull 2 0x1f842))
private theorem q845xRead21Ok : q845xRead21.Valid 4 Sample.dphi :=
  ((Grid.certified768.dphi.short 2 0x1102b (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x1f842 (by decide +kernel)))
private def q845xRead22 : Source := ((Grid.aux768.dphi.pull 2 0x1122c).append 2 (Grid.aux1024.dphi.pull 2 0x1fa43))
private theorem q845xRead22Ok : q845xRead22.Valid 4 Sample.dphi :=
  ((Grid.certified768.dphi.short 2 0x1122c (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x1fa43 (by decide +kernel)))
private def q845xRead23 : Source := (((Grid.page11776.price.slice 128 1).append 1 (Grid.page12288.price.pull 2 0x0)).append 3 (Grid.page12800.price.slice 256 1))
private theorem q845xRead23Ok : q845xRead23.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.pullFull 2 0x0)).append (Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q845xRead24 : Source := (((Grid.page12288.price.slice 1 1).append 1 (Grid.page12800.price.pull 2 0x20301)).append 3 (Grid.page13824.price.slice 1 1))
private theorem q845xRead24Ok : q845xRead24.Valid 4 Sample.U :=
  (((Grid.verified12288.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.pullFull 2 0x20301)).append (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q845xRead25 : Source := (((Grid.page11776.price.slice 320 1).append 1 (Grid.page12288.price.pull 2 0x30180)).append 3 (Grid.page13312.price.slice 128 1))
private theorem q845xRead25Ok : q845xRead25.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=320) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.pullFull 2 0x30180)).append (Grid.verified13312.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q845xRead26 : Source := (((Grid.page11776.price.slice 321 1).append 1 (Grid.page12288.price.pull 2 0x30381)).append 3 (Grid.page13312.price.slice 129 1))
private theorem q845xRead26Ok : q845xRead26.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=321) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.pullFull 2 0x30381)).append (Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q845xRead27 : Source := ((Grid.page0.discount.slice 490 1).append 1 (Grid.page512.discount.pull 3 0x680402))
private theorem q845xRead27Ok : q845xRead27.Valid 4 Sample.v :=
  ((Grid.verified0.1.slice (i:=490) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 3 0x680402))
private def q845xRead28 : Source := (Grid.page0.discount.pull 4 0x6c35daed7)
private theorem q845xRead28Ok : q845xRead28.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x6c35daed7)
private def q845xRead29 : Source := ((Grid.aux768.psi.pull 2 0x1102b).append 2 (Grid.aux1024.psi.pull 2 0x1f842))
private theorem q845xRead29Ok : q845xRead29.Valid 4 Sample.psi :=
  ((Grid.certified768.psi.short 2 0x1102b (by decide +kernel)).append (Grid.certified1024.psi.short 2 0x1f842 (by decide +kernel)))
private def q845xRead30 : Source := ((Grid.aux768.psi.pull 2 0x1122c).append 2 (Grid.aux1024.psi.pull 2 0x1fa43))
private theorem q845xRead30Ok : q845xRead30.Valid 4 Sample.psi :=
  ((Grid.certified768.psi.short 2 0x1122c (by decide +kernel)).append (Grid.certified1024.psi.short 2 0x1fa43 (by decide +kernel)))
private def q845xRead31 : Source := (((Grid.aux512.psi.pull 2 0x1a02b).append 2 (Grid.aux768.psi.slice 117 1)).append 3 (Grid.aux1024.psi.slice 26 1))
private theorem q845xRead31Ok : q845xRead31.Valid 4 Sample.psi :=
  (((Grid.certified512.psi.short 2 0x1a02b (by decide +kernel)).append (Grid.certified768.psi.slice (i:=117) (m:=1) (by decide +kernel))).append (Grid.certified1024.psi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead32 : Source := ((Grid.aux1024.psi.pull 2 0xae57).append 2 (Grid.aux1280.psi.pull 2 0x1ea26))
private theorem q845xRead32Ok : q845xRead32.Valid 4 Sample.psi :=
  ((Grid.certified1024.psi.short 2 0xae57 (by decide +kernel)).append (Grid.certified1280.psi.short 2 0x1ea26 (by decide +kernel)))
private def q845xRead33 : Source := ((Grid.page512.discount.pull 3 0x5d5a02b).append 3 (Grid.page1024.discount.slice 26 1))
private theorem q845xRead33Ok : q845xRead33.Valid 4 Sample.v :=
  ((Grid.verified512.1.pullFull 3 0x5d5a02b).append (Grid.verified1024.1.slice (i:=26) (m:=1) (by decide +kernel)))
private def q845xRead34 : Source := (Grid.page1024.discount.pull 4 0xfa494ac56)
private theorem q845xRead34Ok : q845xRead34.Valid 4 Sample.v :=
  (Grid.verified1024.1.pullFull 4 0xfa494ac56)
private def q845xRead35 : Source := ((Grid.page512.discount.slice 422 1).append 1 (Grid.page1024.discount.pull 3 0x6a1e855))
private theorem q845xRead35Ok : q845xRead35.Valid 4 Sample.v :=
  ((Grid.verified512.1.slice (i:=422) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 3 0x6a1e855))
private def q845xRead36 : Source := ((Grid.page1536.discount.pull 3 0x5490e71).append 3 (Grid.page2048.discount.slice 54 1))
private theorem q845xRead36Ok : q845xRead36.Valid 4 Sample.v :=
  ((Grid.verified1536.1.pullFull 3 0x5490e71).append (Grid.verified2048.1.slice (i:=54) (m:=1) (by decide +kernel)))
def q845xInput : Cubes := ⟨⟨⟨packedWord(4,39,288233571607379968,0x90000000006000000000c000000000000000000),true⟩,⟨packedWord(4,39,288233674686595072,0xc000000000c0000000018000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230436624851271,0x0),true⟩,⟨packedWord(4,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(4,42,288233086141857792,0x8c9d000000176f80000002edf00000000000000000),true⟩,⟨packedWord(4,41,288234696620376064,0xbb7c0000002edf000000000000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288231406943862784,0x0),true⟩,⟨packedWord(4,0,288231475663339520,0x0),true⟩⟩⟩
def q845xLeaf : LeafData := ⟨⟨⟨q845xRead1,q845xRead2⟩,⟨⟨packedWord(4,30,288230405411176448,0xc00000010000000400000000000000),true⟩,⟨q845xRead3,q845xRead4⟩⟩,⟨⟨packedWord(4,34,288231822481948672,0x940000000f00000003c000000000000000),true⟩,⟨q845xRead5,q845xRead6⟩⟩,⟨packedWord(4,0,288246311102838836,0x0),packedWord(4,0,288250367272216987,0x0)⟩,⟨q845xRead7,q845xRead8⟩,⟨⟨q845xRead9,⟨q845xRead10,q845xRead11⟩⟩,⟨q845xRead12,⟨q845xRead13,q845xRead14⟩⟩⟩,⟨q845xRead15,q845xRead16⟩,⟨q845xRead17,q845xRead18⟩,⟨⟨packedWord(4,31,288231477817448149,0xb04ca8b4f58bd125556b419),packedWord(4,31,288231479620825984,0x12abea0c165a25efe6de8a66)⟩,⟨packedWord(4,37,288237906059642898,0xa1ef9817394a57068555e43b58d8000000000),packedWord(4,37,288239954097661979,0xe19549f923203a367ce228870896000000000)⟩,⟨packedWord(4,37,288230579985228110,0x1dd29bcd6236187a2f11b0c3d178),packedWord(4,38,288230612007097511,0xa3c1cde2064a273200f0f389cd7f)⟩,⟨packedWord(4,30,288231446921005424,0x2439e76656be8c271e4157f),true⟩,⟨packedWord(4,38,288231915341648949,0xf3a1995b25fb6f2e30b000000000002fcee3ca),true⟩⟩⟩,⟨⟨q845xRead19,(some ⟨⟨q845xRead20,⟨q845xRead21,q845xRead22⟩⟩,⟨q845xRead10,q845xRead14⟩,⟨⟨q845xRead9,⟨q845xRead10,q845xRead11⟩⟩,⟨q845xRead12,⟨q845xRead13,q845xRead14⟩⟩⟩⟩)⟩,⟨⟨q845xRead23,q845xRead24⟩,⟨q845xRead25,q845xRead26⟩,q845xRead27,q845xRead28,⟨packedWord(4,35,288231514619566546,0x7cde83118f9bd0623457d50d1d),packedWord(4,34,288231522999398972,0x2645b02c59916c0b17c95e7e17)⟩,⟨packedWord(4,38,288232356952479782,0x922ef4f3dcc52f4dd2c314bd374b0000000000),packedWord(4,38,288232356953193479,0x922efc2138c52f57429314bd5d0a4000000000)⟩,⟨packedWord(4,38,288232409883910954,0xbea8731c09838c8628f60e3218a3c000000000),packedWord(4,38,288232409884663304,0xbea87cd1c5838c996e960e3265ba4000000000)⟩⟩,⟨⟨packedWord(4,37,288230579985228110,0x1dd29bcd6236187a2f11b0c3d178),packedWord(4,38,288230612007097511,0xa3c1cde2064a273200f0f389cd7f),packedWord(4,37,288230594830110955,0x22b8d5d40e9dbc41dd9d2870cbbe),packedWord(4,37,288230594830110956,0x22b8d5d40e9dbc41dd9d2870cbbe)⟩,⟨packedWord(4,36,288231177429747712,0x72210bd80ed5518c3aed5518c3a),packedWord(4,37,288231251280890980,0x1afeba9511beb76e63b5aebefd14),packedWord(4,37,288231214363384753,0x1bfdca9a49d0849ee6727d31dd15),packedWord(4,37,288231214363384754,0x1bfdca9a49d0849ee6727d31dd15)⟩,⟨packedWord(4,36,288231204045846621,0xc6d3bbc4545b9039c345b9039c3000000000),packedWord(4,36,288231222761906001,0xf46e4788f811ab8053811ab8053000000000),packedWord(4,36,288231213518599684,0xdee8991b964b77b91864b77b918000000000),packedWord(4,36,288231213518599685,0xdee8991b964b77b91864b77b918000000000)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,35,288231268541771351,0x33690c7560000000032b0cd8e8af28fa936),packedWord(4,35,288231322222490464,0x103a1d12e000000002f0edf7e77bec3ed62),packedWord(4,35,288231296454845194,0x21463c8ae0000000030fee438b5205d2008),packedWord(4,35,288231296454845195,0x21463c8ae0000000030fee438b5205d2008)⟩⟩,⟨packedWord(4,38,288232356952479782,0x922ef4f3dcc52f4dd2c314bd374b0000000000),packedWord(4,38,288232409884663304,0xbea87cd1c5838c996e960e3265ba4000000000),packedWord(4,38,288232383479819784,0xa8d0050f81257397151495ce5c544000000000),packedWord(4,38,288232383479819785,0xa8d0050f81257397151495ce5c544000000000)⟩,⟨packedWord(4,40,288235113433568620,0x2ed59759860000000000cd925e9259587833d7d0),packedWord(4,41,288237155414393746,0xd34d7141a00000000002d324788641fbc727816f),packedWord(4,41,288236022558150877,0x1412370b09800000000021c67babd5adc00c20bff),packedWord(4,41,288236022558150878,0x1412370b09800000000021c67babd5adc00c20bff)⟩,⟨⟨packedWord(4,0,288246311102838836,0x0),packedWord(4,0,288250367272216987,0x0),packedWord(4,0,288248110210224289,0x0),packedWord(4,0,288248110210224290,0x0)⟩,⟨packedWord(4,40,288235113433568620,0x2ed59759860000000000cd925e9259587833d7d0),packedWord(4,41,288237155414393746,0xd34d7141a00000000002d324788641fbc727816f),packedWord(4,41,288236022558150877,0x1412370b09800000000021c67babd5adc00c20bff),packedWord(4,41,288236022558150878,0x1412370b09800000000021c67babd5adc00c20bff)⟩,packedWord(4,40,288235113433568620,0x2ed59759860000000000cd925e9259587833d7d0),packedWord(4,41,288237155414393746,0xd34d7141a00000000002d324788641fbc727816f)⟩⟩,(some ⟨⟨⟨q845xRead29,q845xRead30⟩,⟨q845xRead10,q845xRead14⟩,⟨⟨q845xRead9,⟨q845xRead10,q845xRead11⟩⟩,⟨q845xRead12,⟨q845xRead13,q845xRead14⟩⟩⟩,⟨q845xRead31,q845xRead32⟩,⟨packedWord(4,36,288231283709471565,0x5b9241d54b8de2d1e2b8de2d1e2),packedWord(4,36,288231340723341814,0x4c0239466991eaa6bce755c580e)⟩⟩,⟨packedWord(4,37,288232275431794060,0xe98ddf4809fde4870fd716de1188000000000),packedWord(4,38,288232380050689491,0xa7dc3cfc594a2a3402f5cad0e0d98000000000),packedWord(4,38,288232326339165017,0x8ccf956d90de577811243fd0ded90000000000),packedWord(4,38,288232326339165018,0x8ccf956d90de577811243fd0ded90000000000)⟩⟩)⟩
theorem q845xLeafValid : q845xLeaf.Valid 4 := ⟨⟨⟨q845xRead1Ok,q845xRead2Ok⟩,⟨q845xRead3Ok,q845xRead4Ok⟩,⟨q845xRead5Ok,q845xRead6Ok⟩,⟨q845xRead7Ok,q845xRead8Ok⟩,⟨⟨q845xRead9Ok,⟨q845xRead10Ok,q845xRead11Ok⟩⟩,⟨q845xRead12Ok,⟨q845xRead13Ok,q845xRead14Ok⟩⟩⟩,⟨q845xRead15Ok,q845xRead16Ok⟩,⟨q845xRead17Ok,q845xRead18Ok⟩⟩,⟨⟨q845xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q845xRead20Ok,⟨q845xRead21Ok,q845xRead22Ok⟩⟩,⟨q845xRead10Ok,q845xRead14Ok⟩,⟨⟨q845xRead9Ok,⟨q845xRead10Ok,q845xRead11Ok⟩⟩,⟨q845xRead12Ok,⟨q845xRead13Ok,q845xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q845xRead23Ok,q845xRead24Ok⟩,⟨q845xRead25Ok,q845xRead26Ok⟩,q845xRead27Ok,q845xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q845xRead29Ok,q845xRead30Ok⟩,⟨q845xRead10Ok,q845xRead14Ok⟩,⟨⟨q845xRead9Ok,⟨q845xRead10Ok,q845xRead11Ok⟩⟩,⟨q845xRead12Ok,⟨q845xRead13Ok,q845xRead14Ok⟩⟩⟩,⟨q845xRead31Ok,q845xRead32Ok⟩⟩)⟩
def q845xPay : BasicRead := ⟨⟨q845xRead33,q845xRead34⟩,⟨q845xRead35,q845xRead36⟩,(.right ⟨packedWord(4,40,288235403143262354,0xf73bcf0b40397a635cdf397a635cdf0000000000),packedWord(4,41,288236029727843667,0xeb23ff2719ba9025ff541d4812ffaa00000000000)⟩ ⟨⟨packedWord(4,38,288232356952479782,0x922ef4f3dcc52f4dd2c314bd374b0000000000),packedWord(4,38,288232409884663304,0xbea87cd1c5838c996e960e3265ba4000000000)⟩,⟨packedWord(4,36,288230442308127002,0x3319e6cb765d7bebb7a42ef5691),packedWord(4,37,288230498026734419,0x1a65217fc9a9cb2ae193f9a74bda)⟩⟩),⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩⟩
theorem q845xPayValid : q845xPay.Valid 4 := ⟨⟨q845xRead33Ok,q845xRead34Ok⟩,⟨q845xRead35Ok,q845xRead36Ok⟩⟩
theorem q845xCheck : Mixed.ExactPayment.basic q845xLeaf 4 pMidSix .long q845xInput q845xPay = true := by decide +kernel
theorem q845xDone  : Solved pMidSix .long 1 4 q845xInput := Mixed.ExactPayment.basic_sound q845xLeafValid q845xPayValid q845xCheck
end FreeOrder.FullInfo.Packed.GenSixLong
