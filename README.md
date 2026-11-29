# Mathematics in Lean 한국어 번역

[한국어 교재 읽기](https://pseudo-lab.github.io/mathematics_in_lean_source_ko/) · [영어 원문 읽기](https://leanprover-community.github.io/mathematics_in_lean/) · [원본 저장소](https://github.com/avigad/mathematics_in_lean_source)

가짜연구소(PseudoLab) 13기 **LeanAgent** 팀이 진행하는 *Mathematics in Lean* 한국어 번역 프로젝트입니다.

원본 교재의 저자는 **Jeremy Avigad와 Patrick Massot**입니다. 이 저장소는 원본을 포크해 한국어 번역본을 별도 사이트로 제공합니다.

번역이 진행 중이며, 미번역 부분은 영어로 표시됩니다. 오역과 수정 제안은 [이슈](https://github.com/Pseudo-Lab/mathematics_in_lean_source_ko/issues)에 남겨 주세요.

## 기여

1. 이슈에서 작업 범위를 확인합니다.
2. `master`에서 작업 브랜치를 만듭니다. 예: `translate/ch02-s01`.
3. 번역 후 로컬 빌드로 문서 표시를 확인합니다.
4. 이 저장소의 `master`를 대상으로 PR을 작성합니다.
5. 다른 기여자의 원문 대조와 용어 검토를 거쳐 병합합니다.

PR에는 번역 범위와 검토가 필요한 표현을 적어 주세요. 번역과 빌드·배포 설정 변경은 별도 PR로 나눕니다.

## 번역 기준

- 원문의 수학적 의미를 유지합니다.
- Lean 코드, 식별자, 정리·전술 이름, 수식은 유지합니다. 코드 수정은 별도로 제안합니다.
- 용어를 일관되게 사용하고, 이견이 있는 표현은 PR에서 논의합니다.
- `TEXT`, `QUOTE`, `TAG`, `EXAMPLES`, `SOLUTIONS` 등 문서 생성용 마크업과 링크·참조 대상을 유지합니다.
- 제목을 번역할 때는 reStructuredText의 밑줄 구분선도 제목 길이에 맞춰 확인합니다.

## 저장소 구조

| 경로 | 역할 |
| --- | --- |
| `MIL/` | 장별 교재 본문과 Lean 예제 |
| `sphinx_source/` | 교재 사이트 설정과 공통 자료 |
| `scripts/` | 교재·실습 파일 생성 도구 |
| `user_repo_source/` | 생성되는 실습용 저장소의 공통 자료 |
| `docs/upstream-readme.md` | 원본 영문 README 보관본 |

각 절의 `.lean` 파일에 있는 `/- TEXT:` 블록의 설명문과 자연어 주석을 번역합니다. 장·절 제목도 해당 `.rst` 또는 `.lean` 파일에서 수정합니다. 기존 파일 경로는 유지합니다.

`source/`, `build/`, `user_repo/`는 빌드 과정에서 생성됩니다. 이 폴더의 파일을 직접 번역하지 않습니다.

## 로컬 빌드

Python 3와 `make`가 설치된 환경에서 실행합니다. 다음 명령은 macOS와 Linux 기준입니다.

```bash
git clone https://github.com/Pseudo-Lab/mathematics_in_lean_source_ko.git
cd mathematics_in_lean_source_ko
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r scripts/requirements.txt
make html
python -m http.server 8000 --bind 127.0.0.1 --directory build/html
```

서버 실행 후 [http://localhost:8000/](http://localhost:8000/)에 접속합니다. 서버 종료는 `Ctrl+C`입니다.

수정 후 가상환경이 활성화된 다른 터미널에서 `make html`을 다시 실행하고 브라우저를 새로고침합니다. HTML 생성에는 Lean 설치가 필요하지 않습니다. Lean 예제·증명 검증은 [원본 개발 안내](docs/upstream-readme.md)를 참고하세요.

## 배포

`master`에 병합하면 GitHub Actions가 교재를 생성해 GitHub Pages에 배포합니다. 실행 결과는 [Actions](https://github.com/Pseudo-Lab/mathematics_in_lean_source_ko/actions)에서 확인합니다.

## 출처와 라이선스

- 원본 교재: *Mathematics in Lean* — Jeremy Avigad, Patrick Massot
- 한국어 번역: 가짜연구소(PseudoLab) 13기 LeanAgent 팀 및 기여자
- 저장소 라이선스: [LICENSE](LICENSE)
- 원본 교재 본문의 라이선스 표기: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) — [교재 설정](sphinx_source/conf.py) 참조

원본의 저작권·라이선스 표기를 유지하며, 한국어 번역으로 변경한 부분과 원저자를 구분해 안내합니다. 원본의 빌드·마크업·테스트에 관한 자세한 설명은 [원본 영문 README](docs/upstream-readme.md)를 참고하세요.
