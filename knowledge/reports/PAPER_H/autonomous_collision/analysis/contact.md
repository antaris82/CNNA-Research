# Kontakt zweier laufender Ω-Anregungen

**Vergleichsrechnung.** Die Vektoren und Drehungen verwenden den benannten Ω-Energieträger. Die Adressierung über `OmegaCell` hängt von eingebauten `Int`- und `Nat`-Typen ab. Die Portierung dieser Daten und der zugehörigen Beweise auf die NumberFoundation bleibt offen.

**Anschluss an Paper D2 und H, mit Bezügen zu E und F.** In `Contact.lean` erzeugt eine feste reversible Abbildung auf dem benannten Ω-Energieträger einen gerichteten Energieaustausch. Die Begegnung wird durch die ankommenden Zustände bestimmt. Nach der Begegnung laufen die beeinflussten Komponenten frei weiter. Das Modell liefert eine konkrete Grenze für die Deutung des Rückstoßes als Bewegung eines gebundenen Körpers.

## Was zusätzlich gewählt wird

Wir übernehmen die beiden orthogonalen Modenfamilien von `OmegaCell`. Je drei benachbarte Adressen bilden eine Zelle. Am Index $3j$ läuft eine Kontrollamplitude mit, an $3j+1$ und $3j+2$ die beiden Nutzamplituden. Die Buchstaben A und B markieren zwei Koordinaten, die auf beiden Leitungen vorkommen dürfen. Die rechts laufende Kontrollamplitude gehört zur A-Bilanz, die links laufende zur B-Bilanz. Die Markierung, die Verdreifachung, die Kreuzung bei $j=0$ und das Kopplungsgesetz sind Modellentscheidungen. Die freie Geschwindigkeit beträgt eine Zelle pro Makroschritt.

Die beiden Kontrollamplituden an der Kreuzung seien $a,b$. Der Kontakt dreht dort das rechte und das linke Nutzpaar mit derselben reellen Drehung

$$
k=ab,\qquad u=\frac{1-k^2}{1+k^2},\qquad v=\frac{2k}{1+k^2},\qquad
R_k=\begin{pmatrix}u&-v\\v&u\end{pmatrix}.
$$

Die Formel wählt die Einheit des Kopplungsmaßes. Eine gemeinsame Reskalierung der Amplituden verändert die Dynamik. Ein physikalischer Maßstab für die Kopplung ist offen. Die Kontrollamplituden werden mittransportiert und bleiben am Kontakt selbst unverändert. Der Nenner besitzt einen konstruktiven unteren Abstand von null. `sep`, `recip` und `recip_spec` realisieren die Division auf den nativen Cauchy-Repräsentanten und zeigen die Verträglichkeit mit dem Quotienten. Die Vorschrift verwendet keinen Gleichheitstest reeller Zahlen.

Anschließend laufen alle Kanäle drei Elementarschritte durch das freie Wort mit beiden Zusatzdrehungen gleich der Identität. Der so definierte Makroschritt `step` hat keine Zeitvariable im Gesetz. Die Gegenbewegung nimmt zuerst den Transport zurück und liest danach für die Rückdrehung genau dasselbe Produkt der Kontrollamplituden ab. `step_inverse` beweist beide Umkehrgleichungen für **beliebige** globale Ω-Zustände. `run_energy` beweist die Erhaltung der gesamten Trägerenergie für alle Schrittzahlen bei festem Wort. `direction_balance` belegt am Kontakt die separate Erhaltung der Energie je Richtung.

## Wann und wo der Eingriff geschieht

Die Steuerung ist intern. Sei $r_i,\ell_i$ die Ablesung der beiden Leitungen am Anfang. Dann gilt am Kontakt vor Makroschritt $m+1$ exakt

$$
k_m=r_{-3m}\,\ell_{3m}.
$$

`drive` beweist dies für $3m\le w$ bei Wortbreite $w$. Wenn diese Produkte durchgängig null sind und $3n\le w$, ist nach $n$ Schritten sogar der **vollständige Ω-Vektor** gleich dem freien Ergebnis ohne Kontakt (`miss_all`). Ein Zeitversatz kann die Begegnung verhindern. Er erzeugt keine zusätzliche Energie.

Der stärkere Satz `stream_scattering` betrifft die Nutzsignale für beliebige Anfangsdaten einschließlich einer besetzten Umgebung. Bezeichne mit $S_j$ das Paar aus den zwei rechten Nutzamplituden bei $j$ und den zwei linken bei $-j$. Dann gilt

$$
S_{n+1}(x_{m+n+1})=(R_{k_m}\oplus R_{k_m})S_{-m}(x_0)
$$

für $3m+5\le w$ und $3(n+1)+5\le w$. Die Formel betrifft nur diese Ablesungen. Der übrige Anfangszustand kann weitere Steuerpulse enthalten. Für jede vorgegebene endliche Beobachtung genügt ein festes entsprechend großes Wort. Damit ist noch keine einzige auf ganz Ω ausgewählte unendliche Schaltung konstruiert.

Bei zwei isolierten Dreierblöcken mit Kontrollen $a,b$ und Nutzpaaren $X,Y$ ist auch die ganze Lösung bestimmt. Vor der Begegnung laufen sie von den Positionen $-m$ und $+m$ zur Kreuzung. Nach weiteren $n+1$ Schritten stehen die Blöcke mit Nutzpaaren $R_{ab}X,R_{ab}Y$ bei $n+1$ und $-(n+1)$. `two_body` gibt die vollständige Vektorgleichheit für $w=J+3$ mit $J\ge3\max(m,n)+2$. Die Größen $m,n$ dienen der Präparation und Auswertung. Der Beobachter schaltet den Kontakt zu keinem Zeitpunkt ein oder aus.

## Arbeit, Rückstoß und Trägheitsprobe

Für die beiden markierten Beiträge setzen wir

$$
E_A=a^2+X_1^2+Y_1^2,\qquad J_A=a^2+X_1^2-Y_1^2,
$$

$$
E_B=b^2+X_2^2+Y_2^2,\qquad J_B=-b^2+X_2^2-Y_2^2.
$$

`state_energy` identifiziert $E_A+E_B$ für die isolierten Pakete mit der Ω-Energie. `total_E` und `total_J` beweisen die beiden Erhaltungen für die Drehung. $J$ bezeichnet die Differenz der Richtungsenergien. Die physikalische Identifikation mit einem Impuls erfordert einen zusätzlichen Nachweis.

Für $X=(x,0)$ und $Y=(0,y)$ ergibt sich mit $h=v^2$ durch `exchange`

$$
\Delta E_A=h(y^2-x^2)=-\Delta E_B,\qquad
\Delta J_A=-h(x^2+y^2)=-\Delta J_B.
$$

Bei $x^2=y^2$ gibt es Rückstoß im Richtungsstrom ohne Nettoenergieübertragung. Bei $a=b=1,x=1,y=2$ werden die Nutzbelegungen vollständig vertauscht. Die Kontrollanteile laufen weiter. Für A ergibt sich $(E_A,J_A)=(2,2)\mapsto(5,-3)$ und für B $(5,-5)\mapsto(2,0)$. Der Gesamtstrom bleibt $-3$, die Gesamtenergie sieben.

Das Entscheidende ist die Breite. Schreibe $D_A=E_A^2-J_A^2$. Für die beiden auslaufenden A-Beiträge ist das Produkt aus Gesamtenergie und zweitem Ortsmoment abzüglich des Quadrats des ersten Moments gleich

$$
D_A t^2,\qquad D_A=4(a^2+u^2x^2)v^2 y^2 .
$$

Nach Division durch $E_A^2$ ergibt sich die Varianz in Zelleinheiten. `marker_mass`, `marker_width`, `incident_mass`, `created_mass` und `width_growth` beweisen die zugrunde liegenden Identitäten und die strikte Positivität bei $a,b,y,t>0$. Der anfangs rein gerichtete A-Beitrag hat $D_A=0$. Der Endwert ist positiv. Der Schwerpunkt kann also bei geänderter Energie gleichförmig weiterlaufen, während die markierten Beiträge auseinanderfliegen. Die Lesart einer unveränderten trägen Masse scheitert für dieses Beispiel.

## Starke Gegenproben und Restbudget

- `nonadditive` liefert zwei einzelne Ω-Zustände, die der Kontakt unverändert lässt und deren Summe er verändert. `single_no_linear_effect` zeigt, weshalb eine additive Abbildung, die beide festlässt, das nicht leisten könnte. Die Nichtlinearität ist hier als bilineare Steuerung eingebaut. Ihre Ableitung aus einer größeren autonomen linearen Entwicklung ist offen.
- `sign_blind` zeigt bei einseitigen Nutzpaaren dieselben Änderungen für entgegengesetzte Kontrollvorzeichen. `reflected_factor` beweist für reziproke Kontrollprodukte identische Sinusanteile bei umgekehrtem Kosinus. Ein größerer Einsatz erzeugt also keinen monoton größeren Übertrag.
- `budget_identity` liefert die exakte Bilanz
  $$
  v^2+(abv)^2+(a-vb)^2+(ub)^2=a^2+b^2.
  $$
  Daher gilt $h\le a^2+b^2$ (`drive_budget`). Bei einer Folge ankommender orthogonaler Kontrollpaare ist die Summe der Drehanteile höchstens die Summe ihrer Energien. Ein positiver Mindestdrehanteil pro Begegnung kann bei endlichem anfänglichem Kontrollbudget und ohne Recycling nur endlich oft erreicht werden. Für die Anwendung auf ein unendliches Wort müssen die Fortsetzung und der zugängliche Rest begründet werden.

Das Modell zeigt einen möglichen Kontaktmechanismus. Es enthält keine mitgeführte gebundene Uhr und keine Herleitung einer allgemeinen Lorentzdynamik. Insbesondere wäre eine gemittelte Gangrate aus den auslaufenden getrennten Anteilen eigens zu rechtfertigen.

## Prüfung

Lean 4.35.0 prüfte 84 öffentliche Sätze mit Warnungen als Fehler. Der gezielte Kernel-Replay war erfolgreich. 12 Axiomabfragen ergaben allein `Quot.sound`, 72 zusätzlich `propext`. Die rationale Gegenrechnung `tests/contact.py` iteriert die beiden freien Drehschichten auch am Rand. Sie vergleicht 625 isolierte Paketfälle, 686 Ablesungen bei besetzter Umgebung und 20 Versatzfälle mit der geschlossenen Rechnung. Die Fallzahlen bezeichnen Prüfungen desselben Modells.
